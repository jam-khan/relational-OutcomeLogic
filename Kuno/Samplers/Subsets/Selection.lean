import Kuno.Samplers.Subsets.Bitmap

/-!
# Choosing a known-size subset sampler

The caller supplies k output words and up to extra additional data words.
A choice is valid for clients of the final set under independent refill.
Each scheduled implementation has its own exact tape contract.
-/

/-!
## Partial Fisher–Yates

Start with the identity permutation. Skip the first m = n − k rounds of
inside-out Fisher–Yates. At round i the untouched slot i still contains i,
so one load suffices for the swap. The prefix follows Algorithm R with
capacity m on the same tape. The suffix holds its complement.
-/

namespace Kuno.Subset.Partial
open Lang Lang.Programs RelOL RelOL.Prob
open scoped Kuno.Lang.Slots

def pool (n : ℕ) : Data := (List.range n).map word

private def swap : Cmd :=
  block [.op (.load i%3 i%0 v%2), .op (.store i%0 v%1 v%3), .op (.store i%0 v%2 v%1)]

private def rounds : Cmd :=
  .seq (.loop Code.more (block [Code.ticket, swap, Code.inc])) (done "Sample" [v%1])

/-- Argument m is the number of omissions. Return the last n − m positions. -/
def entry : Entry 64 sig where
  body := .branch (.lt (.len i%0) v%0) (done "Invalid" [])
    (block [.op (.set i%1 v%0), .op (.set i%0 (.len i%0)), rounds])
  checked := by rfl

variable {m n r : ℕ} {s : Stage} {t : S}

/-! ### Coupling to the prefix reservoir -/

private def cut (m : ℕ) (s : Stage) : Stage := ⟨s.i, s.a.take m⟩

private theorem restrictFeed (m n : ℕ) (s : Stage) (xs : Tape 64) :
    feed false n (cut m s) xs =
      (cut m (feed false n s xs).1, (feed false n s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have stepEq : step false (cut m s) x = cut m (step false s x) := by
      unfold step
      cases h : trial M (s.i+1) x.val <;> simp [cut, h, update, List.take_set]
    simp only [feed, show (cut m s).i = s.i from rfl, stepEq, ih]
    split <;> rfl

private theorem project (m n : ℕ) (s : Stage) (t : S) :
    takeRows m (target false n [] s t) = target false n [] (cut m s) t := by
  simp only [target, restrictFeed]
  simp [takeRows, reply, pack, cut, List.map_take]
  rfl

private theorem lengthFeed (n : ℕ) (s : Stage) (xs : Tape 64) :
    (feed false n s xs).1.a.length = s.a.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : s.i < n
    · simp only [feed, h, ite_true, ih]
      unfold step
      split <;> simp [update]
    · simp [feed, h]

private structure Inv (m n : ℕ) (s : Stage) : Prop where
  start : m ≤ s.i
  perm : s.a.Perm (List.range n)
  untouched : ∀ j, s.i ≤ j → ∀ h : j < s.a.length, s.a[j] = j

private theorem Inv.length (p : Inv m n s) : s.a.length = n := by
  simpa using p.perm.length_eq

private def next (s : Stage) (r : ℕ) (hr : r < s.a.length) : Stage :=
  ⟨s.i+1, (s.a.set s.i s.a[r]).set r s.i⟩

private theorem advance (p : Inv m n s) (hi : s.i < s.a.length) (hr : r < s.a.length)
    (le : r ≤ s.i) :
    Inv m n (next s r hr) ∧ cut m (next s r hr) = cut m (update false s r) := by
  have perm := (Array.swap_perm (xs := s.a.toArray) (i := s.i) (j := r)
    (by simpa) (by simpa)).toList
  rw [Array.toList_swap] at perm
  simp only [List.getElem_toArray, p.untouched _ le_rfl hi] at perm
  refine ⟨⟨p.start.trans (Nat.le_succ _), perm.trans p.perm, ?_⟩, ?_⟩
  · intro j hj bound
    change s.i + 1 ≤ j at hj
    simp only [next, List.getElem_set_ne (show r ≠ j by omega),
      List.getElem_set_ne (show s.i ≠ j by omega)]
    exact p.untouched j (by omega) _
  · have skip : (s.a.take m).length ≤ s.i := by
      rw [List.length_take]
      exact (min_le_left _ _).trans p.start
    simp [cut, next, update, List.take_set, List.set_eq_of_length_le skip]

private theorem swap_exec (ok : Ready n [] s t) (rank : t.store.slot[2].toNat = r)
    (hi : s.i < s.a.length) (hr : r < s.a.length) :
    ∃ z, Exec swap t z ∧ Ready n [] ⟨s.i,(next s r hr).a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  let u := t.perform (.load i%3 i%0 v%2)
  have read : Ready n [] s u ∧ u.store.slot[2].toNat = r ∧ u.store.slot[3] = word s.a[r] ∧
      u.tape = t.tape ∧ u.cursor = t.cursor := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
      simp [u, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
        rank, pack_get hr, ok.count, ok.idx, ok.mem]
  obtain ⟨p,code,val,ut,uc⟩ := read
  let v := u.perform (.store i%0 v%1 v%3)
  have size : s.i < (pack s.a []).size := by simpa [pack]
  have write : Ready n [] ⟨s.i,s.a.set s.i s.a[r]⟩ v ∧ v.store.slot[2].toNat = r ∧
      v.tape = t.tape ∧ v.cursor = t.cursor := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp only [v, State.perform, State.active, p.live, BEq.rfl, ↓reduceIte, Op.eval,
        List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
        Expr.eval, p.idx, p.row, size, val, pack_set hi, Vector.eq_mk, Vector.toArray_set,
        p.count, code, ut, uc]
    rw [p.mem]
    rfl
  obtain ⟨q,code,vt,vc⟩ := write
  obtain ⟨z,run,ready,zt,zc⟩ := writeAt q v%2 code (by simpa [pack])
    (pack_set (by simpa) [] s.i)
  exact ⟨z,.seq (.op ..) (.seq (.op ..) run),ready,zt.trans vt,zc.trans vc⟩

/-- The caller can still see the whole permutation when a request interrupts a call. -/
def permutation (n : ℕ) (x : Result 64) : Prop :=
  ∃ a : List ℕ, a.Perm (List.range n) ∧ x.memory = #[pack a []]

private theorem loop (fit : n < M) {s : Stage} {t : S} (ok : Ready n [] s t) (p : Inv m n s) :
    ∃ z, Exec rounds t z ∧ permutation n z.result ∧
      takeRows m z.result = takeRows m (target false n [] s t) := by
  have guard : Code.more.holds t = true ↔ s.i < n := by
    simp [Code.more, Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.count,
      ok.idx, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases lt : s.i < n
  · obtain ⟨u,read,out⟩ := ticket false fit lt ok
    rcases out with ⟨off,mem,eq⟩ | ⟨r,hr,post,rank,short,eq⟩
    · have off' : Code.more.holds u = false := by simp [Test.holds,off]
      exact ⟨u, .seq (.step (guard.mpr lt) (.seq read (Exec.inert _ off)) (.stop off'))
        (Exec.inert _ off), ⟨_,p.perm,by simp [State.result,mem]⟩, congrArg _ eq⟩
    · have hi : s.i < s.a.length := by rwa [p.length]
      have h : r < s.a.length := by omega
      obtain ⟨v,write,q,vt,vc⟩ := swap_exec post rank hi h
      obtain ⟨w,add,ready,wt,wc⟩ := inc q (by dsimp; omega)
      have tape := wt.trans vt
      have cursor := wc.trans vc
      obtain ⟨inv,cutEq⟩ := advance p hi h (by omega)
      obtain ⟨z,run,good,res⟩ := loop fit (s := next s r h) ready inv
      unfold rounds at run
      cases run with
      | seq rest last =>
        refine ⟨z, .seq (.step (guard.mpr lt) (.seq read (.seq write add)) rest) last, good, ?_⟩
        rw [res, ← eq, project, project, cutEq]
        simp [target,tape,cursor]
  · refine ⟨_,.seq (.stop (Bool.eq_false_iff.mpr (mt guard.mp lt))) (.op ..),
      ⟨_,p.perm,?_⟩,congrArg (takeRows m) ?_⟩ <;>
      simp [State.perform, State.result, State.active, Op.eval, Expr.eval, ok.live, ok.mem,
        asWord ok.idx, target, stopped _ _ _ _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length
decreasing_by rw [tape]; exact short

private theorem run (fit : n < M) (le : m ≤ n) (xs : Tape 64) :
    ∃ z, Exec entry.body {store := input m (pool n), tape := xs} z ∧
      permutation n z.result ∧ takeRows m z.result = answer false n (pool m) xs := by
  let s : Stage := ⟨m, List.range n⟩
  let t : S := {store := input m (pool n), tape := xs}
  let u := (t.perform (.set i%1 v%0)).perform (.set i%0 (.len i%0))
  have small := le.trans_lt fit
  have ok : Ready n [] s u := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [-Nat.reducePow, u, t, s, input, pool, State.perform, State.active, Op.eval,
        Store.put, Expr.eval, word, pack, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt small]
  have inv : Inv m n s := ⟨le_rfl, .refl _, fun j _ h => List.getElem_range h⟩
  obtain ⟨z,h,p,eq⟩ := loop fit ok inv
  refine ⟨z,.no ?_ (.seq (.op ..) (.seq (.op ..) h)), p, ?_⟩
  · apply Bool.eq_false_iff.mpr
    simp [-Nat.reducePow, Test.holds, Test.eval, Expr.eval, State.active, input, pool,
      BitVec.ult_iff_lt, BitVec.lt_def, word, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt small, le]
  · have cutEq : cut m s = initial false n (pool m).length := by
      simp [s, cut, pool, initial, List.take_range, min_eq_left le]
    rw [eq, project, cutEq]
    have hlen : (feed false n (initial false n (pool m).length) xs).1.a.length =
        (pool m).length := by rw [lengthFeed]; simp [initial]
    have tape : u.tape = xs := rfl
    have cur : u.cursor = 0 := rfl
    simp only [target, answer, tape, cur, Nat.zero_add, reply, pack, hlen, List.drop_length,
      List.drop_nil]

/-! ### The suffix is the complement of the prefix -/

def suffix (m : ℕ) (x : Result 64) : Exit :=
  (x.control, (((x.memory[0]?.getD #[]).toList.drop m).map BitVec.toNat).toFinset)

def dual (n : ℕ) (y : Exit) : Exit := (y.1, excluded n y.2)

private theorem partition (a : List ℕ) (h : a.Perm (List.range n)) (m : ℕ) :
    (a.drop m).toFinset = excluded n (a.take m).toFinset := by
  have split : (a.take m ++ a.drop m).Perm (List.range n) := by simpa
  have disjoint := (List.nodup_append.mp (split.symm.nodup List.nodup_range)).2.2
  ext i
  have mem := split.mem_iff (a := i)
  simp only [List.mem_append, List.mem_range] at mem
  simp only [excluded, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun hi => ⟨mem.mp (.inr hi), fun bad => disjoint i bad i hi rfl⟩,
    fun ⟨lt,out⟩ => (mem.mpr lt).resolve_left out⟩

private theorem complementary (fit : n < M) {x : Result 64} (h : permutation n x) :
    suffix m x = dual n (observe (takeRows m x)) := by
  obtain ⟨a,p,mem⟩ := h
  have id : (a.map word).map BitVec.toNat = a := by
    rw [List.map_map]
    exact List.map_congr_left (g := fun j => j) (fun j hj =>
      Nat.mod_eq_of_lt ((List.mem_range.mp (p.mem_iff.mp hj)).trans fit)) |>.trans (List.map_id _)
  simp only [suffix, dual, takeRows, observe, mem, pack, List.drop_nil, List.append_nil]
  simpa only [Array.getElem?_singleton, ite_true, Option.getD_some, List.toList_toArray,
    List.map_take, List.map_drop, id, Prod.mk.injEq, true_and] using partition a p m

/-- On every tape the suffix, status and cursor match the complement of
the prefix reservoir. This includes interrupted rounds and low-product retries. -/
theorem execute (fit : n < M) (le : m ≤ n) (xs : Tape 64) :
    ∃ z, Exec entry.body {store := input m (pool n), tape := xs} z ∧
      permutation n z.result ∧ suffix m z.result = dual n (observe (answer false n (pool m) xs)) ∧
      z.result.cursor = (answer false n (pool m) xs).cursor := by
  obtain ⟨z,h,p,eq⟩ := run fit le xs
  exact ⟨z,h,p,by rw [← eq, complementary fit p], by rw [← eq]; rfl⟩

open Schedule

/-- Independent refill gives a uniform subset of size n − m. Order and cursor are private. -/
theorem fresh (fit : n < M) (le : m ≤ n) :
    pushforward (suffix m) (freshLaw entry.body (input m (pool n))) =
      pushforward (complete n) (uniformSet n (n-m)) := by
  have len : (pool m).length = m := by simp [pool]
  have ok : (pool m).length ≤ n := by rwa [len]
  let a : Call sig Exit := ⟨entry, input m (pool n), suffix m⟩
  let b : Call sig Exit := ⟨kernel false, input n (pool m), dual n ∘ observe⟩
  have replay (xs : Tape 64) : a.law (.replay xs) = b.law (.replay xs) := by
    obtain ⟨z,run,_,eq,_⟩ := execute fit le xs
    obtain ⟨u,ref,ans⟩ := Subset.execute false fit ok xs
    simp only [Call.law, a, b, Supply.law, run.tape_sem, ref.tape_sem, pushforward_pure,
      Function.comp_apply, eq, ans]
  have same := Call.ofReplay a b rfl rfl (fun y => y.1.needs)
    (fun _ => rfl) (fun _ => rfl) replay .fresh
  refine same.trans ?_
  change pushforward (fun x => dual n (observe x)) (freshLaw _ _) = _
  rw [← pushforward_pushforward, Subset.fresh false fit ok, len, pushforward_pushforward,
    ← complementLaw le, pushforward_pushforward]
  rfl

end Kuno.Subset.Partial

/-! ## Algorithm selection and compilation -/

namespace Kuno.Subset
open Lang RelOL RelOL.Prob Schedule

inductive Method where
  | reservoir | scan | bitmap | partialShuffle
  deriving Repr, DecidableEq, BEq

namespace Method

def code : Method → Entry 64 sig
  | reservoir => kernel false
  | scan => kernel true
  | bitmap => Bits.floydBits
  | partialShuffle => Partial.entry

def arg (n k : ℕ) : Method → ℕ
  | partialShuffle => n-k
  | _ => n

def buffer (n : ℕ) (b : Data) : Method → Data
  | bitmap => Bits.buffer n b
  | partialShuffle => Partial.pool n
  | _ => b

def view (n k : ℕ) : Method → Result 64 → Exit
  | bitmap => observe ∘ Bits.visible k
  | partialShuffle => Partial.suffix (n-k)
  | _ => observe

def call (n : ℕ) (b : Data) (a : Method) : Call sig Exit :=
  ⟨a.code, input (a.arg n b.length) (a.buffer n b), a.view n b.length⟩

/-- The extra word at the end of the bitmap also covers n divisible by 64. -/
def scratch (n k : ℕ) : Method → ℕ
  | bitmap => 65 + n / 64
  | partialShuffle => n-k
  | _ => 0

variable {n : ℕ} {b : Data} {a : Method}

theorem words (a : Method) (le : b.length ≤ n) :
    (a.call n b).words = b.length + a.scratch n b.length := by
  cases a <;> simp [call, Call.words, input, buffer, Bits.buffer, Bits.masks,
    Partial.pool, scratch] <;> omega

/-- The size bound prevents arithmetic wraparound in the bitmap layout. -/
theorem law (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) :
    (a.call n b).law .fresh = pushforward (complete n) (uniformSet n b.length) := by
  cases a with
  | reservoir => exact fresh false fit le
  | scan => exact fresh true fit le
  | bitmap =>
    have p : Bits.Params n b := ⟨fit,le,by simp [scratch] at size; omega⟩
    exact projected (e := Bits.floydBits) true fit le (Bits.visible b.length)
      (fun _ => rfl) (Bits.execute p)
  | partialShuffle =>
    have h := Partial.fresh fit (Nat.sub_le n b.length)
    rw [Nat.sub_sub_self le] at h
    exact h

theorem total (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) (xs : Tape 64) :
    ∃ t, Exec a.code.body { store := (a.call n b).store, tape := xs } t := by
  cases a with
  | reservoir => exact (execute false fit le xs).imp fun _ h => h.1
  | scan => exact (execute true fit le xs).imp fun _ h => h.1
  | bitmap =>
    have p : Bits.Params n b := ⟨fit,le,by simp [scratch] at size; omega⟩
    exact (Bits.execute p xs).imp fun _ h => h.1
  | partialShuffle => exact (Partial.execute fit (Nat.sub_le n b.length) xs).imp fun _ h => h.1

end Method

open Method

/-- A fixed heuristic. Favor the smaller draw count, use a short scan for tiny
samples and avoid a population-sized initialization on sparse workloads. -/
def select (n k extra : ℕ) : Method :=
  if n-k < k then reservoir
  else if k ≤ 4 then .scan
  else if n / 8 ≤ k ∧ n-k ≤ extra then partialShuffle
  else if 65 + n / 64 ≤ extra ∧ k + (65 + n / 64) < M then bitmap
  else if k ≤ 128 ∧ k*k ≤ n then .scan
  else reservoir

variable {n k : ℕ} {b : Data}

theorem feasible (fit : n < M) (le : k ≤ n) (extra : ℕ) :
    (select n k extra).scratch n k ≤ extra ∧ k + (select n k extra).scratch n k < M := by
  unfold select
  split_ifs <;> simp only [scratch] <;> omega

/-- The reference and the selected implementation both fit. Any continuation
using only the final exit can consume this certificate with Chain.bind. -/
theorem selected (fit : n < M) (le : b.length ≤ n) (extra : ℕ) :
    Chain .fresh (b.length + extra) (reservoir.call n b) ((select n b.length extra).call n b) := by
  obtain ⟨room,size⟩ := feasible fit le extra
  refine ⟨?_,?_,?_⟩
  · rw [Method.words _ le]; simp [scratch]
  · rw [Method.words _ le]; exact Nat.add_le_add_left room _
  · rw [reservoir.law fit le (by simpa [scratch] using le.trans_lt fit),
      Method.law _ fit le size]

/-- Invalid requests fall back to the reservoir's checked rejection path.
There is no initialization, random read or write to the output buffer. -/
theorem invalid_selected (fit : n < M) (len : b.length < M) (bad : n < b.length)
    (extra : ℕ) (plan : Artifact (select n b.length extra).code) (xs : Tape 64) :
    Returns plan n b xs ⟨.done "Invalid" [], #[b.toArray], 0⟩ := by
  have pick : select n b.length extra = reservoir := ite_eq_left (by omega)
  revert plan
  rw [pick]
  exact fun plan => invalid_compiled (f := false) plan fit len bad xs

/-- For any checked schedule of the chosen kernel, the decoded answers on
representable tapes induce the uniform law in the limit of independent refill.
The scheduled entry fits the same caller data budget as the unscheduled choice. -/
theorem selected_compiled (fit : n < M) (le : b.length ≤ n) (extra : ℕ)
    (plan : Artifact (select n b.length extra).code) :
    let a := select n b.length extra
    Chain .fresh (b.length + extra) (reservoir.call n b) {a.call n b with entry := plan.entry} ∧
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Returns plan (a.arg n b.length) (a.buffer n b) xs (out xs)) ∧
      (⨆ k, Weight.bind (pushforward out (iid (uniform M) k))
        (fun r => delivered (a.view n b.length r))) =
        pushforward (complete n) (uniformSet n b.length) := by
  let a := select n b.length extra
  have chain := (selected fit le extra).schedule plan
  have size := (feasible fit le extra).2
  choose t run using a.total fit le size
  refine ⟨chain, fun xs => (t xs).result, fun xs => machine plan ⟨_, run xs, rfl⟩, ?_⟩
  have live : (a.call n b).store.control.needs = false := rfl
  have detect (r : Result 64) : (a.view n b.length r).1.needs = r.control.needs := by
    cases a <;> rfl
  have h : pushforward (a.view n b.length) (freshLaw plan.entry.body (a.call n b).store) =
      pushforward (complete n) (uniformSet n b.length) :=
    chain.law.symm.trans (reservoir.law fit le (by simpa [scratch] using le.trans_lt fit))
  rw [← h, fresh_observed _ live _ (fun y => y.1.needs) detect 0]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k),
    finiteLaw_of_exec _ _ k (fun xs => (t xs).result)
      (fun xs => ⟨_,(plan.same _ _).mp (run xs),rfl⟩)]
  simp only [bind_pushforward]
  rfl

end Kuno.Subset

/-! ## Projecting sampled positions to payloads

Clients such as a row lookup or a graph complement index observe a
multiset. Distinct positions can map to the same payload. -/

namespace Kuno.Subset.Projection
open Lang Schedule RelOL RelOL.Prob
open Finset (range)

variable {α : Type} {n k : ℕ} {b : Data} {row : ℕ → α}

/-- Every sample of k distinct positions is equally likely. Equal payloads from
different positions retain their multiplicity and their probabilities add. -/
noncomputable def sample (row : ℕ → α) (n k : ℕ) : Weight (Multiset α) :=
  pushforward (fun ids : Finset ℕ => ids.val.map row) (uniformSet n k)

theorem sample_probability (le : k ≤ n) : Weight.IsProbability (sample row n k) := by
  rw [sample, Weight.IsProbability, mass_pushforward]
  exact probability le

/-- The suffix of partial Fisher–Yates and the prefix of bitmap Floyd exclude
private workspace. The other methods have no workspace. -/
def keys (a : Method) (n k : ℕ) (r : Result 64) : Multiset ℕ :=
  let raw := (r.memory[0]?.getD #[]).toList
  let visible := match a with
    | .bitmap => raw.take k
    | .partialShuffle => raw.drop (n-k)
    | _ => raw
  (visible.map BitVec.toNat : List ℕ)

private theorem keys_view (a : Method) (r : Result 64) :
    (keys a n k r).toFinset = (a.view n k r).2 := by
  cases a <;> simp [keys, Method.view, Partial.suffix, Bits.visible, takeRows, observe]

private theorem keys_card {a : Method} {xs : Tape 64} {t : S} (le : b.length ≤ n)
    (run : Exec a.code.body { store := (a.call n b).store, tape := xs } t) :
    (keys a n b.length t.result).card = b.length := by
  have len : (t.result.memory[0]?.getD #[]).size = (a.buffer n b).length := by
    simpa [State.result, Method.call, input] using run.bufferSize ⟨0, by decide⟩
  cases a <;> simp [keys, len, Method.buffer, Bits.buffer, Partial.pool]
  omega

/-- Reading the raw slots is sound. The k-slot result represents a k-set,
so even a bag join cannot replicate a position. -/
theorem keys_valid (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) {r : Result 64}
    (hr : r ∈ Weight.support (freshLaw a.code.body (a.call n b).store)) :
    keys a n b.length r = (a.view n b.length r).2.val ∧
    (a.view n b.length r).2 ⊆ range n ∧ (a.view n b.length r).2.card = b.length := by
  have hit : a.view n b.length r ∈ Weight.support ((a.call n b).law .fresh) := by
    apply (Weight.mem_support_bind_iff ..).mpr
    exact ⟨r, hr, by simp [Method.call]⟩
  rw [a.law fit le size, pushforward, Weight.mem_support_bind_iff] at hit
  obtain ⟨s, hs, eq⟩ := hit
  simp only [Weight.support_pure, Set.mem_singleton_iff] at eq
  have ok : s ⊆ range n ∧ s.card = b.length := by
    rw [Weight.mem_support_iff, point] at hs
    exact of_not_not fun h => hs (ite_eq_right h)
  have shape : (a.view n b.length r).2 = s := congrArg Prod.snd eq
  have done : r.control.needs = false := by
    have same : (a.view n b.length r).1 = (complete n s).1 := congrArg Prod.fst eq
    cases a <;> exact congrArg Control.needs same
  choose t run using a.total fit le size
  have finite : r ∈ Weight.support (finiteLaw a.code.body (a.call n b).store r.cursor) := by
    rw [Weight.mem_support_iff, finite_exact _ _ _ _ done, ite_eq_left le_rfl]
    exact hr
  rw [finiteLaw_of_exec _ _ _ (fun xs => (t xs).result)
    (fun xs => ⟨_, run xs, rfl⟩), pushforward, Weight.mem_support_bind_iff] at finite
  obtain ⟨xs, _, found⟩ := finite
  simp only [Weight.support_pure, Set.mem_singleton_iff] at found
  have len : (keys a n b.length r).card = b.length := found.symm ▸ keys_card le (run xs)
  refine ⟨?_, shape.symm ▸ ok⟩
  have unique : (keys a n b.length r).Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, keys_view, shape, ok.2, len]
  rw [← keys_view, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr unique]

/-- Apply the client to a bag of positions in the chosen buffer layout. -/
def query (n : ℕ) (b : Data) (a : Method) (use : Multiset ℕ → Multiset α) :
    Call sig (Multiset α) :=
  { a.call n b with view := use ∘ keys a n b.length }

/-- Lift a position sampler to a query. Only reachable ID bags constrain the client. -/
theorem query_law (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) (use : Multiset ℕ → Multiset α)
    (correct : ∀ ids : Finset ℕ, ids ⊆ range n → ids.card = b.length →
      use ids.val = ids.val.map row) :
    (query n b a use).law .fresh = sample row n b.length := by
  have law := congrArg (pushforward (fun y : Exit => y.2.val.map row)) (a.law fit le size)
  rw [Call.law, pushforward_pushforward, pushforward_pushforward] at law
  refine Eq.trans ?_ law
  apply Weight.bind_congr_on_support
  intro r hr
  obtain ⟨eq, inside, count⟩ := keys_valid a fit le size hr
  change Weight.pure (use (keys a n b.length r)) = _
  rw [eq, correct _ inside count]
  rfl

end Kuno.Subset.Projection
