import ProofStudy.Contracts

/-! Change the observation. Each failure below is a distinguishing event with
positive probability on one side and zero probability on the other. The ranked
example also admits a repair that reveals the proposal on every path. -/

namespace Kuno.Study
open RelOL RelOL.Prob Logic
open Speculative (Ticket Decision independent ranked rankedReport trade match_reply token)
open scoped ENNReal

def PublicLaw : Prop := ∀ {q p : ℕ → ℕ} {n : ℕ}
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i),
  (∀ i j : Fin n, p i < q i → p j < q j → i = j) →
  pushforward (fun t => (t.1, independent bal t)) (flat (Ticket q p n)) =
    pushforward (fun d => (d.1, ranked bal d)) (flat (Decision q n))

/-- If at most one row can reject, the tag and token determine the proposal. -/
theorem matchPublic {q p : ℕ → ℕ} {n : ℕ}
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (unique : ∀ i j : Fin n, p i < q i → p j < q j → i = j) (t : Ticket q p n) :
    (t.1, independent bal t) = ((trade bal t).1.1, ranked bal (trade bal t).1) := by
  let d := (trade bal t).1
  have eq : independent bal t = ranked bal d := match_reply bal t
  refine Prod.ext ?_ eq
  change t.1 = d.1
  have tag : t.2.1.val < p t.1 ↔ d.2.val < p d.1 := by
    simpa [independent, ranked] using congrArg Prod.fst eq
  by_cases ok : t.2.1.val < p t.1
  · have hit : Speculative.report bal t = rankedReport bal d := congrArg Prod.snd eq
    simpa [Speculative.report, rankedReport, token, ok, tag.mp ok] using hit
  · exact unique _ _ (lt_of_le_of_lt (not_lt.mp ok) t.2.1.isLt)
      (lt_of_le_of_lt (not_lt.mp (mt tag.mpr ok)) d.2.isLt)

def Separates {A B X : Type} (f : A → X) (g : B → X) :=
  ∃ x, ∃ a, f a = x ∧ ∀ b, g b ≠ x

theorem Separates.ne {A B X : Type} [Fintype A] [Fintype B] {f : A → X} {g : B → X}
    (bad : Separates f g) : pushforward f (flat A) ≠ pushforward g (flat B) := by
  obtain ⟨x, a, hit, miss⟩ := bad
  intro eq
  have h : x ∈ Weight.support (pushforward f (flat A)) := by
    rw [pushforward, Weight.mem_support_bind_iff]
    exact ⟨a, ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), by simp [hit]⟩
  rw [eq, pushforward, Weight.mem_support_bind_iff] at h
  obtain ⟨b, _, out⟩ := h
  simp [Ne.symm (miss b)] at out

namespace Counter
open Shuffle in
def refill (duo : Bool) (x : Fin M) :=
  (outcome duo ⟨1, #[0,1,2]⟩ [x]).control.needs

open Shuffle in
theorem shuffle : Separates (refill true) (refill false) := by
  refine ⟨false, 1, by decide, ?_⟩
  intro x
  simp [refill, outcome, feed, reply, Stage.step, Stage.draw]
  split <;> simp [Lang.Control.needs]

open Subset in
def reservoir (x : Fin 3) := (update false (initial false 3 2) x).a

open Subset in
def floyd (z : Fin 2 × Fin 3) :=
  (update true (update true (initial true 3 2) z.1) z.2).a

theorem subset : Separates reservoir floyd :=
  ⟨[2,1], 0, Subset.order_distinguishes.1, fun z => Subset.order_distinguishes.2 z.1 z.2⟩

open Lang.Programs.Weighted in
theorem valid : Blocks #[3] 4 3 := by
  constructor <;> try decide
  intro i j hi hj
  have h : i = j := by simp at hi hj; omega
  subst j
  exact fun _ => le_rfl

open Lang.Programs.Weighted in
def before (x : Fin (2 ^ 64)) :=
  (answer #[3] 12 (fun i => label #[3] 3 (i / 3)) [x]).control.needs

open Lang.Programs.Weighted in
def after (x : Fin (2 ^ 64)) :=
  (answer (compact #[3] 4 3) 4 (label #[3] 3) [x]).control.needs

open Lang.Programs.Weighted in
theorem weighted : Separates before after := by
  refine ⟨true, 0, by decide, ?_⟩
  intro x
  simp [after, answer, reply, scanned, scan, trial, tag, Lang.Control.needs]

def q (x : ℕ) := if x < 2 then 1 else 0
def p (x : ℕ) := if x < 2 then 0 else 1
theorem bal : ∑ i ∈ Finset.range 4, q i = ∑ i ∈ Finset.range 4, p i := by decide
def original (t : Ticket q p 4) := (t.1, independent bal t)
def reused (d : Decision q 4) := (d.1, Speculative.ranked bal d)

theorem ranked : Separates original reused :=
  ⟨(0, false, 3), ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩, by decide, by decide⟩

abbrev Judgment := {A B X : Type} → [Fintype A] → [Fintype B] → (A → X) → (B → X) → Prop

def Invalid (J : Judgment) : Prop :=
  ¬ J (refill true) (refill false) ∧ ¬ J reservoir floyd ∧
  ¬ J before after ∧ ¬ J original reused

theorem reject {J : Judgment}
    (refute : ∀ {A B X : Type} [Fintype A] [Fintype B] {f : A → X} {g : B → X},
      Separates f g → ¬ J f g) : Invalid J :=
  ⟨refute shuffle, refute subset, refute weighted, refute ranked⟩

end Counter
end Kuno.Study
