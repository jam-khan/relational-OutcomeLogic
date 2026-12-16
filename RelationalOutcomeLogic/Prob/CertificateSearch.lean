import RelationalOutcomeLogic.Prob.Finite
import Mathlib.Data.Finset.Sort

/-!
# Checked search for finite rational outcomes

Try a joint in the given traversal order, then look for deficient events
in both directions. The order and the cut budget affect discovery only.
Every witness is checked over the full state spaces. In particular, an
omitted neighbor cannot turn a failed search into a refutation.
-/

universe u

namespace RelOL.Prob.Finite

open scoped NNRat ENNReal

variable {α β : Type u} {R : α → β → Prop} {μ : Row α} {ν : Row β}

section Joint

variable [Fintype α] [Fintype β]

/-- Check both marginals and the support of a proposed rational joint. -/
def IsJoint (R : α → β → Prop) (μ : Row α) (ν : Row β) (J : Row (α × β)) : Prop :=
  (∀ a, ∑ b, J (a, b) = μ a) ∧ (∀ b, ∑ a, J (a, b) = ν b) ∧
    ∀ a b, J (a, b) ≠ 0 → R a b

instance [DecidableRel R] {J : Row (α × β)} : Decidable (IsJoint R μ ν J) := by
  unfold IsJoint
  infer_instance

/-- A successful joint check supplies the actual joint in the weight model. -/
theorem IsJoint.sound {J : Row (α × β)} (h : IsJoint R μ ν J) :
    IsCoupling R (toWeight μ) (toWeight ν) (toWeight J) := by
  constructor
  · funext a
    change (∑' b, embed (J (a, b))) = embed (μ a)
    rw [tsum_fintype, ← map_sum, h.1]
  · funext b
    change (∑' a, embed (J (a, b))) = embed (ν b)
    rw [tsum_fintype, ← map_sum, h.2.1]
  · intro a b nz
    exact h.2.2 a b fun e => nz (by simp [toWeight, e])

end Joint

/-- Check a finite cover and a strict event-mass gap. -/
def IsDeficit (R : α → β → Prop) (μ : Row α) (ν : Row β)
    (A : Finset α) (B : Finset β) : Prop :=
  (∀ a ∈ A, ∀ b, R a b → b ∈ B) ∧ (∑ b ∈ B, ν b) < ∑ a ∈ A, μ a

instance [Fintype β] [DecidableEq β] [DecidableRel R] {A : Finset α} {B : Finset β} :
    Decidable (IsDeficit R μ ν A B) := by
  unfold IsDeficit
  infer_instance

/-- The two events with the evidence needed to reject a coupling. -/
structure Cut (R : α → β → Prop) (μ : Row α) (ν : Row β) where
  left : Finset α
  right : Finset β
  checked : IsDeficit R μ ν left right

/-- Transfer a checked rational cut to the general refutation API. -/
def Cut.certificate (cut : Cut R μ ν) : MassDeficitCert R (toWeight μ) (toWeight ν) where
  left := cut.left
  right := cut.right
  cover := cut.checked.1
  deficit := by
    rw [eventMass_toWeight, eventMass_toWeight, embed_lt]
    exact cut.checked.2

variable [Fintype α] [Fintype β]

/-- Search returns inspectable data and proofs. Failure to find either kind
of evidence makes no claim about the existence of a coupling. -/
inductive Result (R : α → β → Prop) (μ : Row α) (ν : Row β) where
  | joint (J : Row (α × β)) (checked : IsJoint R μ ν J)
  | deficit (cut : Cut R μ ν)
  | reverse (cut : Cut (flip R) ν μ)
  | unknown

/-- A small projection for `#eval` and `decide +kernel`. -/
def Result.verdict : Result R μ ν → Option Bool
  | .joint .. => some true
  | .deficit _ | .reverse _ => some false
  | .unknown => none

-- Sorting is for display only. Certificate checking needs no order on states.
private def showEvent [LinearOrder α] [Repr α] (r : Row α) (s : Finset α) : String :=
  s!"{reprStr s.sort} has mass {((∑ a ∈ s, r a) : ℚ)}"

instance [LinearOrder α] [LinearOrder β] [Repr α] [Repr β] : Repr (Result R μ ν) where
  reprPrec r _ := Std.Format.text <| match r with
    | .joint J _ =>
      let edges := (Finset.univ.sort : List α).product (Finset.univ.sort : List β)
      let entries := (edges.filter fun e => J e ≠ 0).map fun e =>
        s!"{reprStr e} ↦ {(J e : ℚ)}"
      "joint [" ++ String.intercalate ", " entries ++ "]"
    | .deficit c => s!"deficit — left {showEvent μ c.left}, right {showEvent ν c.right}"
    | .reverse c => s!"reverse deficit — right {showEvent ν c.left}, left {showEvent μ c.right}"
    | .unknown => "unknown"

/-- Only a checked joint gives a positive verdict. -/
theorem Result.coupled (r : Result R μ ν) (h : r.verdict = some true) :
    Coupled R (toWeight μ) (toWeight ν) := by
  cases r with
  | joint J ok => exact ⟨toWeight J, ok.sound⟩
  | _ => simp [verdict] at h

/-- Both directions of a strict deficit rule out the proposed coupling. -/
theorem Result.refutes (r : Result R μ ν) (h : r.verdict = some false) :
    ¬ Coupled R (toWeight μ) (toWeight ν) := by
  cases r with
  | deficit cut => exact cut.certificate.refutes
  | reverse cut => exact fun hc => cut.certificate.refutes hc.swap
  | _ => simp [verdict] at h

variable [DecidableEq α] [DecidableEq β]

-- Reserve as much as possible on each allowed edge, in caller-specified order.
-- Bad orders can strand mass. Only the independent check can certify a joint.
private def greedy (R : α → β → Prop) [DecidableRel R] (μ : Row α) (ν : Row β)
    (xs : List α) (ys : List β) : Row (α × β) :=
  let start : Row α × Row β × Row (α × β) := (μ, ν, fun _ => 0)
  let final := (xs.product ys).foldl (fun (l, r, j) (a, b) =>
    if R a b then
      let w := min (l a) (r b)
      (Function.update l a (l a - w), Function.update r b (r b - w),
        Function.update j (a, b) (j (a, b) + w))
    else (l, r, j)) start
  final.2.2

private def findCut (R : α → β → Prop) [DecidableRel R] (μ : Row α) (ν : Row β)
    (xs : List α) : Option (Cut R μ ν) :=
  xs.sublists.findSome? fun as =>
    let A := as.toFinset
    let B := Finset.univ.filter fun b => ∃ a ∈ A, R a b
    if h : IsDeficit R μ ν A B then some ⟨A, B, h⟩ else none

/-- Try all listed edges once and, on failure, subsets of the first
`cutLimit` listed states on either side. Use short lists for kernel reduction.
Even incomplete or repeated lists are safe. -/
def search (R : α → β → Prop) [DecidableRel R] (μ : Row α) (ν : Row β)
    (xs : List α) (ys : List β) (cutLimit : ℕ := 8) : Result R μ ν :=
  let J := greedy R μ ν xs ys
  if h : IsJoint R μ ν J then .joint J h
  else if let some cut := findCut R μ ν (xs.take cutLimit) then .deficit cut
  else if let some cut := findCut (fun b a => R a b) ν μ (ys.take cutLimit) then .reverse cut
  else .unknown

/-- A failed coupling on two output rows rules out the command judgment
for every precondition admitting those initial states. -/
theorem Program.refute (c : Program α) (d : Program β) (a : α) (b : β)
    {P : RAssn α β} (pre : P (Weight.pure a) (Weight.pure b))
    (bad : ¬ Coupled R (toWeight (c.run a)) (toWeight (d.run b))) :
    ¬ Generic.Derives P c.toCmd d.toCmd (couple R) := by
  intro proof
  have out : couple R (semLift c.toCmd (Weight.pure a)) (semLift d.toCmd (Weight.pure b)) :=
    proof.sound _ _ pre
  rw [semLift_pure, semLift_pure, sem_toCmd, sem_toCmd] at out
  exact bad out

end RelOL.Prob.Finite
