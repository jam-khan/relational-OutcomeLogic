import Kuno.Scheduling.Word
import Kraken.X64.Parser
import Kraken.X64.SIMD

/-! # Packing independent draws -/

/-!
## Contract, proof and compilation

Packing two independent 32-bit samples into one 64-bit draw. The caller
must supply at least two words and allow a change to the consumption count.
-/

namespace Kuno.Schedule.Pack

open Lang Logic RelOL RelOL.Prob
open scoped ENNReal

def shape : Shape :=
  { slots := 2, args := 0, results := [("Pair", 2)], requests := [("Restart", 0)] }

private def low (x : Slot shape) : Expr 64 shape := .mask (.slot x) (.lit 4294967295)
private def x : Slot shape := ⟨0, by decide⟩
private def y : Slot shape := ⟨1, by decide⟩

def original : Entry 64 shape where
  body := .seq (.read x "Restart" []) (.seq (.read y "Restart" [])
    (.op (.ret "Pair" [low x, low y])))
  checked := by rfl

def packed : Entry 64 shape where
  body := .seq (.read x "Restart" [])
    (.op (.ret "Pair" [low x, .shr (.slot x) ⟨32, by decide⟩]))
  checked := by rfl

def initial : Store 64 shape := { slot := #v[0, 0], mem := #v[] }
abbrev U := Fin (2 ^ 64)
private abbrev radix := 4294967296

/-- Transpose the four halves of a pair of words. Applying it twice recovers both words. -/
def transpose (p : U × U) : U × U :=
  (⟨p.1.val % radix + radix * (p.2.val % radix), by unfold radix; omega⟩,
   ⟨p.1.val / radix + radix * (p.2.val / radix), by unfold radix; omega⟩)

private theorem involution (p : U × U) : transpose (transpose p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [transpose, radix] <;> omega

private def swap : (U × U) ≃ (U × U) := ⟨transpose, transpose, involution, involution⟩

private def refOut (xs : Tape 64) : Result 64 :=
  (({ store := initial, tape := xs } : State 64 shape).read x "Restart" []
    |>.read y "Restart" [] |>.perform (.ret "Pair" [low x, low y])).result

def out (xs : Tape 64) : Result 64 :=
  (({ store := initial, tape := xs } : State 64 shape).read x "Restart" []
    |>.perform (.ret "Pair" [low x, .shr (.slot x) ⟨32, by decide⟩])).result

private theorem ref_exec (xs : Tape 64) :
    ∃ t, Exec original.body { store := initial, tape := xs } t ∧ t.result = refOut xs :=
  ⟨_, .seq (.read ..) (.seq (.read ..) (.op ..)), rfl⟩

theorem packed_exec (xs : Tape 64) :
    ∃ t, Exec packed.body { store := initial, tape := xs } t ∧ t.result = out xs :=
  ⟨_, .seq (.read ..) (.op ..), rfl⟩

private theorem match_halves (p : U × U) (xs : Tape 64) :
    (refOut (p.1 :: p.2 :: xs)).closed =
    (out ((swap p).1 :: (swap p).2 :: xs)).closed := by
  refine Prod.ext ?_ rfl
  change Control.done "Pair" [BitVec.ofFin p.1 &&& 4294967295, BitVec.ofFin p.2 &&& 4294967295] =
    Control.done "Pair" [BitVec.ofFin (transpose p).1 &&& 4294967295,
      BitVec.ofFin (transpose p).1 >>> (32 : Nat)]
  simp only [Control.done.injEq, List.cons.injEq, and_true, true_and]
  constructor
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofFin, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, transpose, radix]
    rw [show (4294967295 : BitVec 64).toNat = 2^32 - 1 by rfl]
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    omega

noncomputable section

/-- The caller may choose a new finite capacity or fresh draws after each reply. -/
def contract := Contract.buffered Result.closed (fun s k => s = initial ∧ 2 ≤ k)

/-- Both executions return the same visible result with different exact costs. -/
theorem derivation (s : Store 64 shape) (u : Supply 64) (ok : contract.allowed s u) :
    Claim s u original.body packed.body
      (fun r t => r.closed = t.closed ∧ r.cursor = 2 ∧ t.cursor = 1) := by
  cases u with
  | replay => exact False.elim ok
  | finite k =>
    obtain ⟨rfl, hk⟩ := ok
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 2 n]
    apply Claim.of_updates (u := .finite (n + 2))
      (Update.seq (Update.read x _ _) (Update.seq (Update.read y _ _) (Update.op _)))
      (Update.seq (Update.read x _ _) (Update.op _))
    exact inputs_pair swap fun p xs => ⟨match_halves p xs, rfl, rfl⟩
  | fresh =>
    obtain ⟨_, k, valid⟩ := ok
    obtain ⟨rfl, _⟩ := valid k le_rfl
    apply Claim.of_fresh
    apply Align.fuse swap (Update.op _) (Update.op _)
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro _ _ ⟨rfl, rfl⟩ p
      exact ⟨match_halves p [], rfl, rfl⟩

theorem proof : Proves contract original.body packed.body :=
  fun s u ok => (derivation s u ok).post fun _ _ h => h.1

theorem equivalent : contract.Equivalent original.body packed.body := proof.sound

def closedRule : Rule original Result.closed (fun s k => s = initial ∧ 2 ≤ k) :=
  Rule.ofEquivalent original packed equivalent

/-- The original control-only API follows by forgetting the empty memory. -/
def rule : Rule original Result.control (fun s k => s = initial ∧ 2 ≤ k) :=
  closedRule.map Prod.fst

/-- The fresh-input conclusion does not require the two cursors to agree. -/
theorem fresh :
    pushforward Result.closed (freshLaw original.body initial) =
    pushforward Result.closed (freshLaw packed.body initial) :=
  equivalent initial .fresh ⟨rfl, 2, fun _ hk => ⟨rfl, hk⟩⟩

/-- Joint observation of exhaustion and words consumed. -/
def usage (r : Result 64) := (r.control.needs, r.cursor)

/-- Exact costs at every capacity, including the two different exit kinds
when both implementations have consumed the only available word. -/
theorem finite_usage (k : ℕ) :
    pushforward usage (finiteLaw original.body initial k) =
      Weight.pure (decide (k < 2), min k 2) ∧
    pushforward usage (finiteLaw packed.body initial k) =
      Weight.pure (decide (k < 1), min k 1) := by
  rw [finiteLaw_of_exec _ _ _ _ ref_exec, finiteLaw_of_exec _ _ _ _ packed_exec,
    pushforward_pushforward, pushforward_pushforward]
  constructor
  all_goals
    apply observe_iid_const (uniform_prob (by positivity))
    rintro xs rfl
    match xs with
    | [] | [_] => rfl
    | _ :: _ :: xs =>
      simp only [List.length_cons, show ¬xs.length + 1 + 1 < 2 by omega,
        show ¬xs.length + 1 + 1 < 1 by omega, decide_false,
        min_eq_right (by omega : 2 ≤ xs.length + 1 + 1),
        min_eq_right (by omega : 1 ≤ xs.length + 1 + 1)]
      rfl

/-- At zero both request a restart. At one only the original requests it. -/
theorem finite_closed_iff (k : ℕ) :
    pushforward Result.closed (finiteLaw original.body initial k) =
      pushforward Result.closed (finiteLaw packed.body initial k) ↔ k ≠ 1 := by
  constructor
  · rintro eq rfl
    have e := congrArg (pushforward (fun y => y.1.needs)) eq
    rw [pushforward_pushforward, pushforward_pushforward] at e
    have needs (μ : Weight (Result 64)) :
        pushforward (fun r => r.closed.1.needs) μ = pushforward Prod.fst (pushforward usage μ) :=
      (pushforward_pushforward usage Prod.fst μ).symm
    rw [needs, needs, (finite_usage 1).1, (finite_usage 1).2,
      pushforward_pure, pushforward_pure] at e
    simpa [Weight.pure_apply] using congrFun e true
  · intro h
    by_cases hz : k = 0
    · subst k
      rw [finiteLaw_of_exec _ _ _ _ ref_exec, finiteLaw_of_exec _ _ _ _ packed_exec, iid]
      simp only [pushforward_pure]
      rfl
    · exact closedRule.law initial k ⟨rfl, by omega⟩

private theorem fixed_usage (c : Stmt 64 shape) (n : ℕ)
    (h : ∀ k, 2 ≤ k → pushforward usage (finiteLaw c initial k) = Weight.pure (false, n))
    (u : Supply 64) (ok : contract.allowed initial u) :
    Weight.IsProbability (u.law c initial) ∧ exitWords (u.law c initial) = n := by
  have eq : pushforward usage (u.law c initial) = Weight.pure (false, n) := by
    cases u with
    | replay => exact False.elim ok
    | finite k => exact h k ok.2
    | fresh =>
      rw [Supply.law, fresh_observed c rfl usage Prod.fst (fun _ => rfl) 2]
      exact (iSup_congr fun k => by rw [h _ (le_max_left _ _), Weight.pure_bind]; rfl).trans
        iSup_const
  apply exitWords_of_cursor
  have e := congrArg (pushforward Prod.snd) eq
  rw [pushforward_pushforward, pushforward_pure] at e
  exact e

/-- Both laws are normalized. The closed contract permits halving word
consumption for finite buffers of at least two words and for fresh sampling. -/
theorem word_saving (u : Supply 64) (ok : contract.allowed initial u) :
    (Weight.IsProbability (u.law original.body initial) ∧
      exitWords (u.law original.body initial) = 2) ∧
    (Weight.IsProbability (u.law packed.body initial) ∧
      exitWords (u.law packed.body initial) = 1) := by
  have left := fixed_usage original.body 2 (fun k hk => by
    rw [(finite_usage k).1, min_eq_right hk, decide_eq_false (by omega)]) u ok
  have right := fixed_usage packed.body 1 (fun k hk => by
    rw [(finite_usage k).2, min_eq_right (by omega), decide_eq_false (by omega)]) u ok
  simpa using And.intro left right

/-- The pRelOL coupling certifies a one-word improvement on every admitted call. -/
theorem improves : Improves contract original.body packed.body 1 := by
  have fixed (s u) (ok : contract.allowed s u) : s = initial := by
    cases u with
    | replay => exact False.elim ok
    | finite => exact ok.1
    | fresh =>
      obtain ⟨_, k, valid⟩ := ok
      exact (valid k le_rfl).1
  apply Improves.of_claim
  · intro s u ok
    apply (derivation s u ok).post
    rintro r t ⟨eq, hr, ht⟩
    exact ⟨eq, by rw [hr, ht]; norm_num⟩
  · intro s u ok
    obtain rfl := fixed s u ok
    exact (word_saving u ok).1.1
  · intro s u ok
    obtain rfl := fixed s u ok
    rw [(word_saving u ok).1.2]
    norm_num

/-- The same workloads are distinguishable when the cursor is exposed. -/
theorem full_ne (u : Supply 64) (ok : contract.allowed initial u) :
    u.law original.body initial ≠ u.law packed.body initial := by
  intro eq
  obtain ⟨⟨_, a⟩, ⟨_, b⟩⟩ := word_saving u ok
  rw [eq, b] at a
  norm_num at a

/-- Even a hidden cursor cannot justify replay on a caller-chosen tape. -/
theorem replay_ne :
    pushforward Result.closed (Supply.law original.body initial (.replay [0, 1])) ≠
    pushforward Result.closed (Supply.law packed.body initial (.replay [0, 1])) := by
  obtain ⟨_, hr, er⟩ := ref_exec [0, 1]
  obtain ⟨_, hp, ep⟩ := packed_exec [0, 1]
  simp only [Supply.law, hr.tape_sem, hp.tape_sem, pushforward_pure, er, ep]
  have ne : (refOut [0, 1]).closed ≠ (out [0, 1]).closed := by decide
  intro eq
  simpa [Weight.pure_apply, ne] using congrFun eq (refOut [0, 1]).closed

/-- The compiled pair keeps the joint public result and saves one random word. -/
theorem compiled_saving (a : Artifact packed) (k : ℕ) (hk : 2 ≤ k) :
    let answers := pushforward out (iid (uniform (2 ^ 64)) k)
    pushforward Result.closed (finiteLaw original.body initial k) =
      pushforward Result.closed answers ∧
    exitWords answers + 1 ≤ exitWords (finiteLaw original.body initial k) ∧
    ∀ xs, Compiler.Implements a.entry { store := initial, tape := xs } (out xs) :=
  a.compiledImprovement improves initial k ⟨rfl, hk⟩
    (by unfold Compiler.TagsFit; decide) out packed_exec

theorem compiled (a : Artifact packed) (k : ℕ) (hk : 2 ≤ k) :
    pushforward Result.control (finiteLaw original.body initial k) =
        pushforward (Result.control ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, Compiler.Implements a.entry { store := initial, tape := xs } (out xs) := by
  obtain ⟨law, _, runs⟩ := compiled_saving a k hk
  have eq := congrArg (pushforward Prod.fst) law
  rw [pushforward_pushforward, pushforward_pushforward, pushforward_pushforward] at eq
  exact ⟨eq, runs⟩

end

/-- A public cursor or insufficient input rules out this particular rewrite. -/
structure Selection (capacity : Nat) (publicCursor : Bool) where
  artifact : Artifact packed
  enough : 2 ≤ capacity
  hidden : publicCursor = false

def select (capacity : Nat) (publicCursor : Bool) (script : Script) :
    Except String (Selection capacity publicCursor) := do
  if hidden : publicCursor = false then
    if ok : 2 ≤ capacity then return ⟨← run packed script, ok, hidden⟩
    else throw "packing requires at least two words. One word exposes different exhaustion"
  else throw "packing changes the public cursor from two to one"

/-! ## Four-lane draws

A caller may consume the first lane of each of four independent vectors,
or all four lanes of one vector. The proof uses a uniform product space.
It does not assume that a particular generator realizes this space.
-/

/-- Four lanes in output order. -/
abbrev Quad (α : Type) := α × α × α × α

/-- Take lane zero from each successive vector. -/
def firstLanes {α : Type} (v : Quad (Quad α)) : Quad α :=
  (v.1.1, v.2.1.1, v.2.2.1.1, v.2.2.2.1)

private def columns {α : Type} (v : Quad (Quad α)) : Quad (Quad α) :=
  (firstLanes v,
   (v.1.2.1, v.2.1.2.1, v.2.2.1.2.1, v.2.2.2.2.1),
   (v.1.2.2.1, v.2.1.2.2.1, v.2.2.1.2.2.1, v.2.2.2.2.2.1),
   (v.1.2.2.2, v.2.1.2.2.2, v.2.2.1.2.2.2, v.2.2.2.2.2.2))

/-- Transposing a four-by-four array exhibits the twelve discarded lanes.
An arbitrary decoder sees the same joint law, even when it observes order.
The generator cursor and seeded replay are outside this observation. -/
theorem four_lanes {α β : Type} [Fintype α] [Nonempty α] (decode : Quad α → β) :
    Draws (decode ∘ firstLanes) decode := by
  let swap : Quad (Quad α) ≃ Quad (Quad α) := ⟨columns, columns, fun _ => rfl, fun _ => rfl⟩
  exact Draws.of_equiv (C := Quad α × Quad α × Quad α) swap (fun _ => rfl)

end Kuno.Schedule.Pack

/-!
## Packed SIMD implementation

A fixed-rate vectorization experiment. Two packed words yield four samples.
The proof below describes the lane operations. The memory loop is tested separately.
-/

namespace Kuno.X64.Vector
open Kraken.X64 Kraken.X64.Parser

/-- RDI points to two input words per block, RSI to four output words per block.
RDX is the block count. The caller supplies disjoint input and output storage. -/
def kernel : Program := ⸨prog|
kuno_unpack_pairs:
  cmpq $0, %rdx
  je unpack_done
  vpxor %xmm1, %xmm1, %xmm1
unpack_next:
  vmovdqu (%rdi), %xmm0
  vpunpckldq %xmm1, %xmm0, %xmm2
  vpunpckhdq %xmm1, %xmm0, %xmm3
  vmovdqu %xmm2, (%rsi)
  vmovdqu %xmm3, 16(%rsi)
  addq $16, %rdi
  addq $32, %rsi
  subq $1, %rdx
  cmpq $0, %rdx
  jne unpack_next
unpack_done:
  ret
⸩

/-- Place the two halves of one word in adjacent zero-extended output cells. -/
def splitWord (x : BitVec 64) : BitVec 128 :=
  (x >>> 32) ++ (x &&& 4294967295)

theorem unpack (a b : BitVec 64) (hi : Bool) :
    BitVec.unpack 32 hi (b ++ a) 0 = splitWord (if hi then b else a) := by
  have mask : (4294967295#64) = (0#32 ++ BitVec.allOnes 32) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have range : List.range (128 / 32) = [0,1,2,3] := rfl
  have app (x y : BitVec 64) (n : Nat) :
      BitVec.getLsbD (w := 128) (x ++ y) n =
        if n < 64 then y.getLsbD n else x.getLsbD (n-64) := BitVec.getLsbD_append
  have maskBit (j : Nat) : (4294967295#64).getLsbD j = decide (j < 32) := by
    rw [mask, BitVec.getLsbD_append]
    rw [BitVec.getLsbD_allOnes]
    split <;> simp_all
  have large (x : BitVec 64) : 64 ≤ 32 + (i-64) → x.getLsbD (32 + (i-64)) = false :=
    BitVec.getLsbD_of_ge _ _
  have la := large a
  have lb := large b
  cases hi <;>
    simp [BitVec.unpack, BitVec.ofLanes, range, BitVec.lane, splitWord,
      -BitVec.getLsbD_eq_getElem, app, maskBit, hi'] <;> grind

open Schedule.Pack in
/-- Each unpacked pair has the exact fields returned by the packed sampler. -/
theorem packedFields (a b : U) (hi : Bool) (tail : Lang.Tape 64) :
    ∃ low high : BitVec 64,
      BitVec.unpack 32 hi (BitVec.ofFin b ++ BitVec.ofFin a) 0 = high ++ low ∧
      (out ((if hi then b else a) :: tail)).control = .done "Pair" [low, high] := by
  rw [unpack]
  cases hi <;> exact ⟨_, _, rfl, rfl⟩

end Kuno.X64.Vector
