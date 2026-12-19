import Kuno.Schedule.Law

/-! Packing two independent 32-bit samples into one 64-bit draw. The caller
must supply at least two words and allow a change to the consumption count. -/

namespace Kuno.Schedule.Pack

open Lang RelOL RelOL.Prob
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
    (refOut (p.1 :: p.2 :: xs)).control =
    (out ((swap p).1 :: (swap p).2 :: xs)).control := by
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

private def joint : Weight (U × U) :=
  fun p => uniform (2^64) p.1 * uniform (2^64) p.2

private theorem heads {β : Type} (f : Tape 64 → β) (k : ℕ) :
    pushforward f (iid (uniform (2^64)) (k + 2)) =
      Weight.bind joint fun p =>
        pushforward (fun xs => f (p.1 :: p.2 :: xs)) (iid (uniform (2^64)) k) := by
  rw [iid, iid, pushforward_bind]
  simp only [pushforward_pushforward, pushforward_bind]
  funext b
  simp only [Weight.bind_apply, joint, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

/-- A pRelOL bijection over the first two words transports the output law.
The tail is arbitrary and identical under the coupling. -/
def rule : Rule original Result.control (fun s k => s = initial ∧ 2 ≤ k) where
  target := packed
  law := by
    rintro _ k ⟨rfl, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 n, finiteLaw_of_exec _ _ _ _ ref_exec,
      finiteLaw_of_exec _ _ _ _ packed_exec, pushforward_pushforward,
      pushforward_pushforward, heads, heads]
    have perm : pushforward swap joint = joint := pushforward_equiv swap (fun _ => rfl)
    conv => rhs; rw [← perm, bind_pushforward]
    apply Weight.bind_congr_on_support
    intro p _
    exact congrArg (fun f => pushforward f (iid (uniform (2^64)) n))
      (funext (match_halves p))

theorem compiled (a : Artifact packed) (k : ℕ) (hk : 2 ≤ k) :
    pushforward Result.control (finiteLaw original.body initial k) =
        pushforward (Result.control ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, Compiler.Implements a.entry { store := initial, tape := xs } (out xs) := by
  apply (rule.schedule a).compiled initial k ⟨rfl, hk⟩ (by unfold Compiler.TagsFit; decide) out
  intro xs
  obtain ⟨t, h, eq⟩ := packed_exec xs
  exact ⟨t, (a.same _ _).mp h, eq⟩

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

end Kuno.Schedule.Pack
