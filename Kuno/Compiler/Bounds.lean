import Kuno.Word.Execution

/-! # Bounds analysis -/

/-! ## Range facts -/

namespace Kuno.Compiler
open Lang
variable {g : Shape}

inductive Bound (g : Shape) where
  | index (x : Slot g) (a : Buffer g)
  | cap (x : Slot g) (a : Buffer g)
  | below (x y : Slot g)
  | covers (a b : Buffer g)
  | positive (x : Slot g)
  | narrow (x : Slot g)
  | zero (x : Slot g)
  | front (i : Slot g) (a : Buffer g)
  | gap (i : Slot g) (a : Buffer g) (parity : Nat)
  | span (x : Slot g) (a : Buffer g)
  | factor (product operand : Slot g)
  | scale (x i : Slot g)
  | rank (x i : Slot g)
  deriving DecidableEq, Repr

abbrev Guard (g : Shape) := List (Bound g)

def Bound.deps : Bound g → List (Slot g)
  | .index x _ | .cap x _ => [x]
  | .below x y => [x, y]
  | .covers .. => []
  | .positive x | .narrow x | .zero x | .front x _ | .gap x .. | .span x _ => [x]
  | .factor x i | .scale x i | .rank x i => [x,i]

def guardOf (enabled : Bool) : Test 64 g → Guard g
  | .lt (.slot x) (.len a) => if enabled then [.index x a] else []
  | .lt (.slot x) (.slot y) => if enabled then [.below x y] else []
  | .neg (.lt (.len b) (.len a)) => if enabled then [.covers a b] else []
  | _ => []

def testFacts (enabled propagate : Bool) : Test 64 g → Guard g
  | .both p q => if propagate then
      testFacts enabled propagate p ++ testFacts enabled propagate q else []
  | q => guardOf enabled q

def inherited (propagate : Bool) (facts : Guard g) :=
  if propagate then facts else []

def unchanged (facts : Guard g) (c : Stmt 64 g) : Guard g :=
  facts.filter fun f => f.deps.all fun x => !(writes c).contains x

def learned (x : Slot g) (a : Buffer g) (i : Slot g) : Guard g :=
  if i = x then [] else [.index i a]

/-- Retain bounds from one step, optionally carrying untouched facts forward. -/
def after (enabled propagate : Bool) (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load x a (.slot i)) =>
    if enabled then learned x a i ++ unchanged facts (.op (.load x a (.slot i))) else []
  | .op (.store ..) => facts
  | c => if propagate then unchanged facts c else []

def copyCaps (facts : Guard g) (x y : Slot g) : Guard g :=
  facts.filterMap fun
    | .index z a | .cap z a => if y = z then some (.cap x a) else none
    | _ => none

def midBounds (facts : Guard g) (x hi : Slot g) : Guard g :=
  facts.filterMap fun
    | .cap z a => if hi = z then some (.index x a) else none
    | _ => none

def generated (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load x a (.slot i)) => learned x a i
  | .op (.set x (.len a)) => [.cap x a]
  | .op (.set x (.slot y)) => copyCaps facts x y
  | .op (.set x (.add (.slot l) (.shr (.sub (.slot h) (.slot l')) k))) =>
    if l = l' ∧ k.val = 1 ∧ Bound.below l h ∈ facts then midBounds facts x h else []
  | _ => []

/-- Choose which facts propagate through a loop body. -/
inductive Analysis where
  | plain | sample | paired
  deriving Repr, DecidableEq

/-- A true conjunct can establish a nonzero divisor even on the slow path
of a sampler whose entry accepts a zero bound. -/
def observation (mode : Analysis) : Test 64 g → Guard g
  | .lt _ (.slot y) => [.positive y]
  | .lt (.slot i) (.len a) => [.front i a]
  | .lt (.slot x) (.lit k) => if k.toNat ≤ 2^32 then [.narrow x] else []
  | .eq (.mask (.sub (.len a) (.slot i)) (.lit m)) (.lit k) =>
    if mode = .paired ∧ m = 1 ∧ k = 0 then [.gap i a 0] else []
  | _ => []

def observations (mode : Analysis) : Test 64 g → Guard g
  | .both p q => observations mode p ++ observations mode q
  | p => observation mode p

def branchFacts (mode : Analysis) (enabled propagate : Bool) (p : Test 64 g) :=
  testFacts enabled propagate p ++ if mode = .plain then [] else observations mode p

/-- Leaving a scalar prologue proves that any remaining work comes in pairs. -/
def exitFacts (mode : Analysis) : Test 64 g → Guard g
  | .both (.lt (.slot i) (.len a)) (.neg (.both _ (.eq
      (.mask (.sub (.len b) (.slot j)) (.lit m)) (.lit k)))) =>
    if mode = .paired ∧ a = b ∧ i = j ∧ m = 1 ∧ k = 0 then [.gap i a 0] else []
  | _ => []

def twoLeft (facts : Guard g) (i : Slot g) (a : Buffer g) :=
  facts.contains (.front i a) && facts.contains (.gap i a 0)

def buffersFor (g : Shape) := List.finRange g.buffers.length

def positive (facts : Guard g) : Expr 64 g → Bool
  | .slot x => facts.contains (.positive x) || facts.any fun
      | .factor p y => y == x && facts.contains (.positive p)
      | _ => false
  | .lit v => v != 0
  | .add (.slot i) (.lit k) => (buffersFor g).any fun a =>
    (k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)
  | _ => false

def narrow (facts : Guard g) : Expr 64 g → Bool
  | .slot x => facts.contains (.narrow x)
  | .lit v => v.toNat < 2^32
  | _ => false

/-- The exclusive upper bound of an index is positive and fits in the buffer. -/
def fitsRange (facts : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => facts.contains (.span x a)
  | .add (.slot i) (.lit k) =>
    (k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)
  | _ => false

def withBuffers (f : Buffer g → Guard g) := (buffersFor g).flatMap f

def stepFacts (facts : Guard g) (x i : Slot g) (a : Buffer g) : Guard g :=
  if x = i ∧ Bound.front i a ∈ facts then
    if Bound.gap i a 0 ∈ facts then [.gap x a 1, .front x a, .index x a]
    else if Bound.gap i a 1 ∈ facts then [.gap x a 0] else []
  else []

/-- Even if the multiplication wraps, a nonzero low half rules out a
zero operand. Both slots have to survive until the division. -/
def factorFact (hi lo : Slot g) : Expr 64 g → Guard g
  | .slot y => if y ≠ hi ∧ y ≠ lo then [.factor lo y] else []
  | _ => []

def productFacts (facts : Guard g) (hi lo : Slot g) (u v : Expr 64 g) : Guard g :=
  match u, v with
  | .add (.slot i) (.lit k), .add (.slot j) (.lit l) =>
    if i = j ∧ k = 1 ∧ l = 2 ∧ i ≠ hi ∧ i ≠ lo then [.scale lo i] else []
  | _, .slot x => facts.filterMap fun
    | .scale y i => if x = y ∧ i ≠ lo ∧ i ≠ hi then some (.rank hi i) else none
    | _ => none
  | _, _ => []

def quotientFacts (facts : Guard g) (q r : Slot g) (u v : Expr 64 g) (a : Buffer g) : Guard g :=
  match u, v with
  | .slot x, .add (.slot i) (.lit k) =>
    if k = 2 ∧ twoLeft facts i a = true ∧ Bound.rank x i ∈ facts then
      [.index q a, .index r a] else []
  | _, _ => []

def sampleFacts (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.set x (.add (.slot i) (.lit k))) => withBuffers fun a =>
    (if fitsRange facts a (.add (.slot i) (.lit k)) then [.span x a, .positive x] else []) ++
    (if k = 1 then stepFacts facts x i a else [])
  | .op (.mulWide hi lo u v) =>
    if hi = lo then [] else
      (if narrow facts u && narrow facts v then [Bound.zero hi] else []) ++
      productFacts facts hi lo u v ++ factorFact hi lo v ++ withBuffers fun a =>
        if fitsRange facts a v then [.index hi a] else []
  | .op (.divRem q r u v) =>
    if q = r then [] else withBuffers fun a =>
      quotientFacts facts q r u v a ++
      (if fitsRange facts a v then [.index r a] else []) ++
      (match u with
      | .slot x => if Bound.index x a ∈ facts then [.index q a, .index r a] else []
      | _ => [])
  | _ => []

/-! ## Propagation through control flow -/

/-- Keep a retry result only if the loop body reestablishes it using
inputs unchanged by every attempt. The zero-trip path needs it too. -/
def postFacts (mode : Analysis) (facts : Guard g) : Stmt 64 g → Guard g
  | .seq a b => postFacts mode (postFacts mode facts a) b
  | .branch _ a b => (postFacts mode facts a).filter (postFacts mode facts b).contains
  | .loop p a =>
    let fixed := unchanged facts a
    if mode = .plain then fixed else
      exitFacts mode p ++ facts.filter fun f => fixed.contains f || (postFacts mode fixed a).contains f
  | c => generated facts c ++ unchanged facts c ++
      if mode = .plain then [] else sampleFacts facts c

def nextFacts (mode : Analysis) (ranges enabled propagate : Bool) (facts : Guard g) (c : Stmt 64 g) :=
  if ranges then postFacts mode facts c else after enabled propagate facts c

/-- Prove each proposed invariant independently, so dropping another
candidate cannot invalidate its proof. -/
def header (mode : Analysis) (ranges : Bool) (p : Test 64 g) (c : Stmt 64 g) (facts : Guard g) : Guard g :=
  if ranges then facts.filter fun f => (postFacts mode (branchFacts mode true true p ++ [f]) c).contains f
  else []

def paired (p : Test 64 g) (facts : Guard g) : Guard g :=
  match p with
  | .lt (.slot x) (.len a) => facts.filterMap fun
    | .covers u v => if a = u then some (.index x v) else none
    | _ => none
  | _ => []

def bodyFacts (mode : Analysis) (ranges enabled propagate : Bool) (p : Test 64 g) (c : Stmt 64 g)
    (facts : Guard g) : Guard g :=
  let inv := header mode ranges p c facts
  branchFacts mode enabled propagate p ++ paired p inv ++ inv

def guardedBy (fact : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => decide (Bound.index x a ∈ fact)
  | _ => false

end Kuno.Compiler

/-!
## Soundness of arithmetic facts

Soundness of sampler range facts. All bounds concern individual words,
including words that will be rejected. No distribution assumption is needed.
-/

namespace Kuno.Compiler
open Lang
set_option maxHeartbeats 450000
variable {g : Shape} {st t : State 64 g} {facts : Guard g} {c : Stmt 64 g}
  {mode : Analysis} {q : Test 64 g}

def Bound.holds (s : State 64 g) : Bound g → Prop
  | .index x a => s.store.slot[x.val].toNat < s.store.mem[a.val].size
  | .cap x a => s.store.slot[x.val].toNat ≤ s.store.mem[a.val].size
  | .below x y => s.store.slot[x.val].toNat < s.store.slot[y.val].toNat
  | .covers a b => (BitVec.ofNat 64 s.store.mem[a.val].size).toNat ≤
      (BitVec.ofNat 64 s.store.mem[b.val].size).toNat
  | .positive x => 0 < s.store.slot[x.val].toNat
  | .narrow x => s.store.slot[x.val].toNat < 2^32
  | .zero x => s.store.slot[x.val] = 0
  | .front i a => s.store.slot[i.val].toNat < (BitVec.ofNat 64 s.store.mem[a.val].size).toNat
  | .gap i a k => let n := (BitVec.ofNat 64 s.store.mem[a.val].size).toNat
                  s.store.slot[i.val].toNat < n → (n - s.store.slot[i.val].toNat) % 2 = k
  | .span x a => 0 < s.store.slot[x.val].toNat ∧
      s.store.slot[x.val].toNat ≤ s.store.mem[a.val].size
  | .factor x y => 0 < s.store.slot[x.val].toNat → s.store.slot[y.val] ≠ 0
  | .scale x i => s.store.slot[x.val].toNat ≤ (s.store.slot[i.val].toNat + 1) *
      (s.store.slot[i.val].toNat + 2)
  | .rank x i => s.store.slot[x.val].toNat < (s.store.slot[i.val].toNat + 1) *
      (s.store.slot[i.val].toNat + 2)

def ValidGuard (facts : Guard g) (st : State 64 g) : Prop :=
  ∀ f ∈ facts, f.holds st

theorem noGuard : st.active = true → ValidGuard [] st := by intro _ _ _; contradiction

theorem ValidGuard.append {a b : Guard g} (h : ValidGuard a st) (k : ValidGuard b st) :
    ValidGuard (a ++ b) st :=
  fun f mem => (List.mem_append.mp mem).elim (h f) (k f)

private theorem evenGap {i : Slot g} {a : Buffer g}
    (h : ((BitVec.ofNat 64 st.store.mem[a.val].size - st.store.slot[i.val]) &&& 1) = 0) :
    (Bound.gap i a 0).holds st := by
  intro lt
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (Nat.le_of_lt lt)] at eq
  exact (Nat.and_one_is_mod _).symm.trans eq

private theorem observedOne (h : q.holds st = true) : ValidGuard (observation mode q) st := by
  intro f mem
  unfold observation at mem
  split at mem <;> try contradiction
  all_goals
    try split at mem <;> try contradiction
    cases List.mem_singleton.mp mem
    simp only [Test.holds, Bool.and_eq_true, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq, beq_iff_eq] at h
  · exact Nat.zero_lt_of_lt h.2
  · exact h.2
  · exact Nat.lt_of_lt_of_le h.2 (by assumption)
  · rename_i ok
    obtain ⟨_, rfl, rfl⟩ := ok
    exact evenGap h.2

theorem observed (h : q.holds st = true) : ValidGuard (observations mode q) st := by
  induction q with
  | both p q ih jh =>
    simp only [Test.holds, Test.eval, Bool.and_eq_true] at h
    exact (ih (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.1⟩)).append
      (jh (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.2⟩))
  | _ => exact observedOne h

theorem exited (h : q.holds st = false) (hs : st.active = true) :
    ValidGuard (exitFacts mode q) st := by
  intro f mem
  unfold exitFacts at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨_, rfl, rfl, rfl, rfl⟩ := ok
  cases List.mem_singleton.mp mem
  intro lt
  simp only [Test.holds, hs, Test.eval, Expr.eval, BitVec.ult_eq_decide, decide_eq_true lt,
    Bool.true_and, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
  exact evenGap (st := st) h.2 lt

private theorem room {i : Slot g} {a : Buffer g} (safe : ValidGuard facts st)
    (h : twoLeft facts i a = true) :
    st.store.slot[i.val].toNat + 2 ≤ (BitVec.ofNat 64 st.store.mem[a.val].size).toNat := by
  simp only [twoLeft, Bool.and_eq_true, List.contains_iff_mem] at h
  have lt := safe _ h.1
  have parity := safe _ h.2 lt
  simp only [Bound.holds] at lt
  omega

private theorem offsetRange {i : Slot g} {a : Buffer g} {k : Word 64} (safe : ValidGuard facts st)
    (h : ((k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)) = true) :
    0 < (st.store.slot[i.val] + k).toNat ∧
    (st.store.slot[i.val] + k).toNat ≤ st.store.mem[a.val].size := by
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · have lt := safe _ hi
    rw [Bound.holds] at lt
    rw [BitVec.toNat_add, show (1 : Word 64).toNat = 1 from rfl]
    omega
  · have lt := room safe hi
    rw [BitVec.toNat_add, show (2 : Word 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega

theorem divisor_ne_zero {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : positive facts e = true) : e.eval st.store ≠ 0 := by
  unfold positive at h
  split at h <;> try contradiction
  · rcases Bool.or_eq_true_iff.mp h with direct | indirect
    · have lt := safe _ (List.contains_iff_mem.mp direct)
      simp only [Bound.holds] at lt
      exact fun eq => Nat.ne_of_gt lt (congrArg BitVec.toNat eq)
    obtain ⟨f, mem, ok⟩ := List.any_eq_true.mp indirect
    cases f <;> simp only at ok <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    obtain ⟨rfl, pos⟩ := ok
    exact safe _ mem (safe _ pos)
  · exact bne_iff_ne.mp h
  · obtain ⟨a, _, ok⟩ := List.any_eq_true.mp h
    exact fun eq => Nat.ne_of_gt (offsetRange safe ok).1 (congrArg BitVec.toNat eq)

private theorem fits {a : Buffer g} {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : fitsRange facts a e = true) :
    0 < (e.eval st.store).toNat ∧ (e.eval st.store).toNat ≤ st.store.mem[a.val].size := by
  unfold fitsRange at h
  split at h <;> try contradiction
  · exact safe _ (List.contains_iff_mem.mp h)
  · exact offsetRange safe h

private theorem half {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : narrow facts e = true) : (e.eval st.store).toNat < 2^32 := by
  unfold narrow at h
  split at h <;> try contradiction
  · exact safe _ (List.contains_iff_mem.mp h)
  · exact of_decide_eq_true h

/-- A high product is less than any positive upper bound on the multiplier.
This applies to the entire candidate stream, before testing the low half. -/
theorem high_lt (u v : Word 64) {n : Nat} (pos : 0 < n) (le : v.toNat ≤ n) :
    (BitVec.ofNat 64 (u.toNat * v.toNat / 2^64)).toNat < n := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
  rw [Nat.mul_comm n]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (Nat.mul_lt_mul_of_pos_right u.isLt pos)

private theorem high_zero {u v : Word 64} (a : u.toNat < 2^32) (b : v.toNat < 2^32) :
    BitVec.ofNat 64 (u.toNat * v.toNat / 2^64) = 0 := by
  have small : u.toNat * v.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b))
      (Nat.mul_lt_mul_of_pos_right a (by decide))
  rw [Nat.div_eq_of_lt small]
  rfl

private theorem onBuffers {f : Buffer g → Guard g} (each : ∀ a, ValidGuard (f a) st) :
    ValidGuard (withBuffers f) st := by
  intro b mem
  obtain ⟨a, _, hv⟩ := List.mem_flatMap.mp mem
  exact each a b hv

private theorem increment {x i : Slot g} {a : Buffer g} (safe : ValidGuard facts st) :
    ValidGuard (stepFacts facts x i a)
      {st with store := st.store.put x (st.store.slot[i.val] + 1)} := by
  intro f mem
  unfold stepFacts at mem
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨rfl, idx⟩ := ok
  have lt := safe _ idx
  simp only [Bound.holds] at lt
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  split at mem
  · rename_i even
    have := safe _ even lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      simp only [Bound.holds, Store.put, Vector.getElem_set_self, BitVec.toNat_add,
        show (1 : Word 64).toNat = 1 from rfl] <;> omega
  · split at mem <;> try contradiction
    rename_i odd
    have := safe _ odd lt
    cases List.mem_singleton.mp mem
    simp only [Bound.holds, Store.put, Vector.getElem_set_self, BitVec.toNat_add,
      show (1 : Word 64).toNat = 1 from rfl]
    omega

private theorem rankProduct {hi lo : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (ne : hi ≠ lo)
    (run : Exec (.op (.mulWide hi lo u v)) st t) (hs : st.active = true) :
    ValidGuard (productFacts facts hi lo u v) t := by
  intro f mem
  unfold productFacts at mem
  split at mem <;> try contradiction
  · rename_i i k j l
    split at mem <;> try contradiction
    rename_i ok
    obtain ⟨rfl, rfl, rfl, h, k⟩ := ok
    cases List.mem_singleton.mp mem
    cases run
    have nh : hi.val ≠ i.val := fun e => h (Fin.ext e.symm)
    have nl : lo.val ≠ i.val := fun e => k (Fin.ext e.symm)
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
      Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt i.isLt nl,
      Vector.getElem_set_ne hi.isLt i.isLt nh, BitVec.toNat_ofNat, BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul (Nat.mod_le ..) (Nat.mod_le ..))
  · obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    cases b <;> simp only at eq <;> try contradiction
    rename_i y i
    split at eq <;> try contradiction
    rename_i ok
    obtain ⟨rfl, h, k⟩ := ok
    cases eq
    cases run
    have nh : hi.val ≠ i.val := fun e => k (Fin.ext e.symm)
    have nl : lo.val ≠ i.val := fun e => h (Fin.ext e.symm)
    have diff : lo.val ≠ hi.val := fun e => ne (Fin.ext e.symm)
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
      Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt i.isLt nl,
      Vector.getElem_set_ne hi.isLt i.isLt nh, Vector.getElem_set_ne lo.isLt hi.isLt diff]
    exact high_lt _ _ (Nat.mul_pos (by omega) (by omega)) (safe _ hb)

private theorem factorSafe {hi lo : Slot g} {u v : Expr 64 g}
    (run : Exec (.op (.mulWide hi lo u v)) st t) (hs : st.active = true) :
    ValidGuard (factorFact hi lo v) t := by
  intro f mem
  unfold factorFact at mem
  split at mem <;> try contradiction
  rename_i y
  split at mem <;> try contradiction
  rename_i ok
  cases List.mem_singleton.mp mem
  cases run
  have nh : hi.val ≠ y.val := fun e => ok.1 (Fin.ext e.symm)
  have nl : lo.val ≠ y.val := fun e => ok.2 (Fin.ext e.symm)
  simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
    Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt y.isLt nl,
    Vector.getElem_set_ne hi.isLt y.isLt nh]
  intro pos zero
  simp [zero] at pos

private theorem mulBounds {hi lo : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (run : Exec (.op (.mulWide hi lo u v)) st t)
    (hs : st.active = true) : ValidGuard (sampleFacts facts (.op (.mulWide hi lo u v))) t := by
  rw [sampleFacts]
  split
  · exact fun _ h => by contradiction
  rename_i ne
  have diff : lo.val ≠ hi.val := fun e => ne (Fin.ext e.symm)
  refine ((ValidGuard.append ?_ (rankProduct safe ne run hs)).append (factorSafe run hs)).append
    (onBuffers ?_)
  · intro f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    cases run
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Store.put,
      Vector.getElem_set_ne lo.isLt hi.isLt diff, Vector.getElem_set_self]
    exact high_zero (half safe (Bool.and_eq_true_iff.mp ok).1) (half safe (Bool.and_eq_true_iff.mp ok).2)
  · intro a f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    cases run
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Store.put,
      Vector.getElem_set_ne lo.isLt hi.isLt diff, Vector.getElem_set_self]
    have fit := fits safe ok
    exact Nat.lt_of_lt_of_le (high_lt _ _ fit.1 (Nat.le_refl _)) fit.2

private theorem splitRank {q r : Slot g} {u v : Expr 64 g} {a : Buffer g}
    (safe : ValidGuard facts st)
    (left : t.store.slot[q.val].toNat = (u.eval st.store).toNat / (v.eval st.store).toNat)
    (right : t.store.slot[r.val].toNat = (u.eval st.store).toNat % (v.eval st.store).toNat)
    (size : t.store.mem[a.val].size = st.store.mem[a.val].size) :
    ValidGuard (quotientFacts facts q r u v a) t := by
  intro f mem
  unfold quotientFacts at mem
  split at mem <;> try contradiction
  rename_i x i k
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨rfl, two, rank⟩ := ok
  have hl := room safe two
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  have nowrap : st.store.slot[i.val].toNat + 2 < 2^64 := Nat.lt_of_le_of_lt hl fit
  simp only [Expr.eval, BitVec.toNat_add, show (2 : Word 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt nowrap] at left right
  rcases List.mem_cons.mp mem with h | h
  · cases h
    rw [Bound.holds, left, size]
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (y := st.store.slot[i.val].toNat + 1) (by omega)).mpr (safe _ rank)) (by omega)
  · cases List.mem_singleton.mp h
    rw [Bound.holds, right, size]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)

private theorem divBounds {q r : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (run : Exec (.op (.divRem q r u v)) st t)
    (hs : st.active = true) (ht : t.active = true) :
    ValidGuard (sampleFacts facts (.op (.divRem q r u v))) t := by
  rw [sampleFacts]
  split
  · exact noGuard ht
  rename_i ne
  have diff : r.val ≠ q.val := fun e => ne (Fin.ext e.symm)
  have size := run.bufferSize
  have values : t.store.slot[q.val].toNat = (u.eval st.store).toNat / (v.eval st.store).toNat ∧
      t.store.slot[r.val].toNat = (u.eval st.store).toNat % (v.eval st.store).toNat := by
    cases run
    simp only [State.perform, hs, ↓reduceIte, Op.eval] at ht ⊢
    split at ht
    · contradiction
    · rename_i nz
      simp only [nz, Bool.false_eq_true, ↓reduceIte, Store.put, Vector.getElem_set_ne r.isLt q.isLt diff, Vector.getElem_set_self,
        BitVec.toNat_udiv, BitVec.toNat_umod, and_self]
  apply onBuffers
  intro a
  refine (ValidGuard.append (splitRank safe values.1 values.2 (size a)) ?_).append ?_
  · intro f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    rw [Bound.holds, values.2, size]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (fits safe ok).1) (fits safe ok).2
  · intro f mem
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    rename_i idx
    rcases List.mem_cons.mp mem with h | h
    · cases h
      rw [Bound.holds, values.1, size]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (safe _ idx)
    · cases List.mem_singleton.mp h
      rw [Bound.holds, values.2, size]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (safe _ idx)

theorem sampleSafe (safe : ValidGuard facts st) (run : Exec c st t) (ht : t.active = true) :
    ValidGuard (sampleFacts facts c) t := by
  have hs := run.active_start ht
  unfold sampleFacts
  split
  · apply onBuffers
    intro a
    apply ValidGuard.append
    · intro f mem
      split at mem <;> try contradiction
      rename_i ok
      have hr := fits safe ok
      cases run
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
          Vector.getElem_set_self] at hr ⊢
      · exact hr
      · exact hr.1
    · split
      · subst_vars
        cases run
        rw [State.perform, ite_eq_left hs]
        exact increment safe
      · exact noGuard ht
  · exact mulBounds safe run hs
  · exact divBounds safe run hs ht
  · exact noGuard ht

end Kuno.Compiler

/-!
## Soundness across branches and loops

Soundness of the bounds analysis, including induction over loop back edges.
-/

namespace Kuno.Compiler
open Lang

variable {g : Shape} {st t : State 64 g} {mode : Analysis} {enabled propagate ranges : Bool}
  {facts : Guard g} {c : Stmt 64 g} {q : Test 64 g}

private theorem guardSingle (h : q.holds st = true) :
    ValidGuard (guardOf enabled q) st := by
  intro f mem
  unfold guardOf at mem
  split at mem <;> try contradiction
  all_goals
    split at mem <;> try contradiction
    cases List.mem_singleton.mp mem
    simp only [Test.holds, Bool.and_eq_true_iff, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h
  · exact Nat.lt_of_lt_of_le h.2 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
  · exact h.2
  · exact h.2

theorem ValidGuard.inherited (h : ValidGuard facts st) :
    ValidGuard (Compiler.inherited propagate facts) st := by
  unfold Compiler.inherited
  split
  · exact h
  · simp [ValidGuard]

theorem guardTrue (h : q.holds st = true) :
    ValidGuard (testFacts enabled propagate q) st := by
  induction q with
  | both p q hp hq =>
    rw [testFacts]
    split
    · simp only [Test.holds, Test.eval, Bool.and_eq_true] at h
      exact (hp (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.1⟩)).append
        (hq (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.2⟩))
    · simp [ValidGuard]
  | _ => exact guardSingle h

theorem branchSafe (h : q.holds st = true) :
    ValidGuard (branchFacts mode enabled propagate q) st := by
  apply (guardTrue h).append
  split
  · exact fun _ h => by contradiction
  · exact observed h

private theorem keep (safe : ValidGuard facts st) (run : Exec c st t) :
    ValidGuard (unchanged facts c) t := by
  intro f mem
  obtain ⟨old, clean⟩ := List.mem_filter.mp mem
  have stable (x : Slot g) (hx : x ∈ f.deps) : t.store.slot[x.val] = st.store.slot[x.val] := by
    have ne : x ∉ writes c := by simpa using List.all_eq_true.mp clean _ hx
    exact run.stable (e := .slot x) fun y hy mem => ne ((List.mem_singleton.mp mem) ▸ hy)
  have prev := safe f old
  cases f <;> simp only [Bound.deps, List.mem_cons, List.not_mem_nil, or_false] at stable
  all_goals simp only [Bound.holds, run.bufferSize] at prev ⊢
  all_goals first
    | exact prev
    | rwa [stable _ rfl]
    | rwa [stable _ (.inl rfl), stable _ (.inr rfl)]

private theorem loaded {x i : Slot g} {a : Buffer g}
    (run : Exec (.op (.load x a (.slot i))) st t) (ht : t.active = true) :
    ValidGuard (learned x a i) t := by
  have hs := run.active_start ht
  intro f mem
  unfold learned at mem
  split at mem <;> try contradiction
  rename_i ne
  cases List.mem_singleton.mp mem
  cases run
  have diff : x.val ≠ i.val := fun eq => ne (Fin.ext eq.symm)
  cases hv : st.store.mem[a.val][st.store.slot[i.val].toNat]? with
  | some v =>
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, hv, Store.put,
      Vector.getElem_set_ne x.isLt i.isLt diff]
    exact (Array.getElem?_eq_some_iff.mp hv).choose
  | none =>
    simp only [State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, hv] at ht
    contradiction

private theorem legacy (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (after enabled propagate facts c) t := by
  unfold after
  split
  · split
    · exact (loaded run ht).append (keep safe run)
    · exact noGuard ht
  · have old := keep safe run
    exact fun f h => old _ (List.mem_filter.mpr ⟨h, List.all_eq_true.mpr (by simp [writes])⟩)
  · split
    · exact keep safe run
    · exact noGuard ht

/-- The nonwrapping distance to the upper bound is positive. Halving
it and adding back the lower endpoint stays strictly below the upper one. -/
theorem midpoint_lt {lo hi : BitVec 64} (h : lo.toNat < hi.toNat) :
    (lo + ((hi - lo) >>> (1 : Nat))).toNat < hi.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (Nat.le_of_lt h),
    Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

private theorem generate (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (generated facts c) t := by
  have hs := run.active_start ht
  unfold generated
  split
  · exact loaded run ht
  · intro f mem
    cases List.mem_singleton.mp mem
    cases run
    simp [Bound.holds, State.perform, hs, Op.eval, Expr.eval, Store.put, Nat.mod_le]
  · rename_i x y
    intro f mem
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    have old := safe _ hb
    cases b <;> simp only at eq <;> try contradiction
    all_goals
      split at eq <;> try contradiction
      subst_vars
      cases eq
      cases run
      simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval,
        Store.put, Vector.getElem_set_self] at old ⊢
      omega
  · rename_i x l hi l' k
    split
    · rename_i ok
      obtain ⟨rfl, hk, lt⟩ := ok
      intro f mem
      obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
      have old := safe _ hb
      cases b <;> simp only at eq <;> try contradiction
      split at eq <;> try contradiction
      subst_vars
      cases eq
      cases run
      simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
        Vector.getElem_set_self, hk]
      exact Nat.lt_of_lt_of_le (midpoint_lt (safe _ lt)) old
    · exact noGuard ht
  · exact noGuard ht

/-- After a retry, the unchanged inputs still establish the bounds
of the most recent successful body. A zero-trip loop uses the entry facts. -/
private theorem retried {a : Stmt 64 g}
    (body : ∀ {s u : State 64 g}, ValidGuard (unchanged facts a) s → Exec a s u →
      u.active = true → ValidGuard (postFacts mode (unchanged facts a) a) u)
    (run : Exec (.loop q a) st t) (ht : t.active = true)
    (fixed : ValidGuard (unchanged facts a) st)
    (entry : ValidGuard (facts.filter (postFacts mode (unchanged facts a) a).contains) st) :
    q.holds t = false ∧ ValidGuard (facts.filter (postFacts mode (unchanged facts a) a).contains) t := by
  generalize eq : Stmt.loop q a = prog at run
  induction run <;> cases eq
  · exact ⟨by assumption, entry⟩
  · rename_i _ step _ again ih
    have latest := body fixed step (again.active_start ht)
    have stable := keep fixed step
    rw [unchanged, unchanged, List.filter_filter] at stable
    simp only [Bool.and_self] at stable
    refine ih ht stable ?_ rfl
    exact fun f mem => latest f (by simpa using (List.mem_filter.mp mem).2)

private theorem postSafe (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (postFacts mode facts c) t := by
  induction c generalizing facts st t with
  | seq a b ia ib =>
    cases run with
    | seq ra rb => exact ib (ia safe ra (rb.active_start ht)) rb ht
  | branch p a b ia ib =>
    intro f h
    rw [postFacts] at h
    obtain ⟨yes, no⟩ := List.mem_filter.mp h
    cases run with
    | yes _ r => exact ia safe r ht f yes
    | no _ r => exact ib safe r ht f (by simpa using no)
  | loop p a ih =>
    have fixed : ValidGuard (unchanged facts a) t := keep (c := .loop p a) safe run
    rw [postFacts]
    split
    · exact fixed
    obtain ⟨exit, latest⟩ := retried (mode := mode) (facts := facts) ih run ht
      (fun f mem => safe f (List.mem_filter.mp mem).1)
      (fun f mem => safe f (List.mem_filter.mp mem).1)
    apply (exited exit ht).append
    intro f mem
    obtain ⟨prior, seen⟩ := List.mem_filter.mp mem
    rcases Bool.or_eq_true_iff.mp seen with h | h
    · exact fixed f (by simpa using h)
    · exact latest f (List.mem_filter.mpr ⟨prior, h⟩)
  | op | read =>
    simp only [postFacts]
    apply ((generate safe run ht).append (keep safe run)).append
    split
    · exact noGuard ht
    · exact sampleSafe safe run ht

theorem guardAfter (safe : st.active = true → ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (nextFacts mode ranges enabled propagate facts c) t := by
  unfold nextFacts
  split
  · exact postSafe (safe (run.active_start ht)) run ht
  · exact legacy (safe (run.active_start ht)) run ht

private theorem pairedSafe (safe : ValidGuard facts st) (hp : q.holds st = true) :
    ValidGuard (paired q facts) st := by
  unfold paired
  split
  · rename_i x a
    intro f mem
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    have old := safe _ hb
    cases b <;> simp only at eq <;> try contradiction
    split at eq <;> try contradiction
    subst_vars
    cases eq
    simp only [Test.holds, Bool.and_eq_true_iff, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq] at hp
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp.2 old)
      (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
  · simp [ValidGuard]

theorem loopSafe (safe : ValidGuard facts st) (hp : q.holds st = true) :
    ValidGuard (bodyFacts mode ranges enabled propagate q c facts) st := by
  have inv : ValidGuard (header mode ranges q c facts) st := by
    unfold header
    split
    · exact fun f h => safe f (List.mem_filter.mp h).1
    · simp [ValidGuard]
  exact ((branchSafe hp).append (pairedSafe inv hp)).append inv

theorem backEdge (safe : ValidGuard facts st) (hp : q.holds st = true) (body : Exec c st t)
    (ht : t.active = true) : ValidGuard (header mode ranges q c facts) t := by
  unfold header
  split
  · intro f mem
    obtain ⟨old, checked⟩ := List.mem_filter.mp mem
    have one : ValidGuard [f] st := by simpa [ValidGuard] using safe f old
    exact postSafe ((branchSafe hp (mode := mode) (enabled := true) (propagate := true)).append one) body ht f
      (by simpa using checked)
  · exact noGuard ht

theorem bodyFacts_header :
    bodyFacts mode ranges enabled propagate q c (header mode ranges q c facts) =
    bodyFacts mode ranges enabled propagate q c facts := by
  have idem : header mode ranges q c (header mode ranges q c facts) = header mode ranges q c facts := by
    cases ranges <;> simp [header, List.filter_filter]
  simp only [bodyFacts, idem]

end Kuno.Compiler
