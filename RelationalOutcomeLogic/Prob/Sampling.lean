import RelationalOutcomeLogic.Prob.Language

/-!
# Coupling rules for random draws

Identity, a weight-preserving bijection and reordering independent samples
give local rules for command derivations. The draw type may differ from the
store type. No rule assumes a finite sample space.
-/

universe u

namespace RelOL.Prob

variable {α β σ τ : Type u}

/-- `n` independent draws from `μ`. -/
noncomputable def iid (μ : Weight α) : Nat → Weight (List α)
  | 0 => Weight.pure []
  | n + 1 => Weight.bind μ fun a => pushforward (a :: ·) (iid μ n)

/-- Independent draws from a probability law have total mass one. -/
theorem iid_probability {μ : Weight α} (hμ : Weight.IsProbability μ) (n : Nat) :
    Weight.IsProbability (iid μ n) := by
  induction n with
  | zero => exact Weight.isProbability_pure _
  | succ n ih =>
    exact hμ.bind fun _ => by simpa only [Weight.IsProbability, mass_pushforward] using ih

/-- Draw from a state-dependent law and update the store with the result. -/
noncomputable def Cmd.draw (law : σ → Weight α) (put : σ → α → σ) : Cmd σ :=
  .sample fun s => pushforward (put s) (law s)

/-- Updating the store after a draw preserves its total mass. -/
@[simp] theorem Cmd.normalized_draw {law : σ → Weight α} {put : σ → α → σ} :
    (Cmd.draw law put).Normalized ↔ ∀ s, Weight.IsProbability (law s) := by
  simp only [Cmd.draw, Cmd.normalized_sample, Weight.IsProbability, mass_pushforward]

/-- A bijection that matches point weights transports the entire distribution. -/
theorem pushforward_equiv {μ : Weight α} {ν : Weight β} (e : α ≃ β)
    (weights : ∀ a, μ a = ν (e a)) : pushforward e μ = ν := by
  classical
  funext b
  rw [pushforward, Weight.bind_apply]
  calc
    _ = ∑' a, ν (e a) * Weight.pure (e a) b := tsum_congr fun a => by rw [weights a]
    _ = ∑' t, ν t * Weight.pure t b := e.tsum_eq (fun t => ν t * Weight.pure t b)
    _ = ν b := by rw [← Weight.bind_apply, Weight.bind_pure]

/-- The bijection rule for two laws. Only supported draws need satisfy the
relation, while weight matching must account for both full marginals. -/
theorem coupled_bijection {μ : Weight α} {ν : Weight β} {R : α → β → Prop} (e : α ≃ β)
    (weights : ∀ a, μ a = ν (e a)) (rel : ∀ a ∈ Weight.support μ, R a (e a)) :
    Coupled R μ ν :=
  (Coupled.of_pushforward (R := flip R) e (pushforward_equiv e weights) rel).swap

/-- Identity coupling with evidence that the shared draw has positive weight. -/
theorem coupled_identity (μ : Weight α) :
    Coupled (fun a b => a = b ∧ a ∈ Weight.support μ) μ μ :=
  coupled_bijection (Equiv.refl _) (fun _ => rfl) (fun _ ha => ⟨rfl, ha⟩)

/-- Two updates on the same random value need only agree on its support. -/
theorem coupled_same_draw {μ : Weight α} {f : α → σ} {g : α → τ} {R : σ → τ → Prop}
    (rel : ∀ a ∈ Weight.support μ, R (f a) (g a)) :
    Coupled R (pushforward f μ) (pushforward g μ) :=
  (coupled_identity μ).pushforward f g (by rintro a _ ⟨rfl, ha⟩; exact rel _ ha)

open scoped ENNReal

/-- Draw a fixed weight and retain a deterministic observation on the right.
The result preserves a coupling and records the mass of the branch, even for
unnormalized inputs and draws of zero mass. -/
theorem quad_sample_map {R : σ → τ → Prop} {S : α → β → Prop}
    {r : ℝ≥0∞} {μ : Weight α} {f : α → β}
    (rel : ∀ a ∈ Weight.support μ, S a (f a)) :
    Generic.quad (Generic.both (couple R) (massEq r r))
      (fun _ => μ) (fun _ => pushforward f μ)
      (Generic.both (couple S) (massEq (r * Weight.mass μ) (r * Weight.mass μ))) := by
  apply Generic.quad_both
  · exact Generic.quad_couple fun _ _ _ =>
      (Coupled.of_pushforward (R := flip S) f rfl rel).swap
  · rintro x y ⟨hx, hy⟩
    simp only [massEq, Weight.outcome_bind, Weight.bind_const, Weight.mass_smul,
      mass_pushforward, hx, hy, and_self]

/-- Couple two draws in opposite orders, feeding both continuations the
same pair of values. Independence is expressed by the two fixed laws. -/
theorem coupled_swap_samples (μ : Weight α) (ν : Weight β)
    {f : α → β → σ} {g : β → α → τ} {R : σ → τ → Prop}
    (rel : ∀ a ∈ Weight.support μ, ∀ b ∈ Weight.support ν, R (f a b) (g b a)) :
    Coupled R (Weight.bind μ fun a => pushforward (f a) ν)
      (Weight.bind ν fun b => pushforward (g b) μ) := by
  unfold pushforward
  rw [Weight.bind_comm ν μ]
  apply (coupled_identity μ).bind
  rintro a _ ⟨rfl, ha⟩
  exact coupled_same_draw (f := f _) (g := fun b => g b _) (rel _ ha)

end RelOL.Prob

namespace RelOL.Generic.Derives

variable {α β σ τ : Type u} {R S : σ → τ → Prop}

/-- Identity coupling for two calls to the very same sampler. -/
theorem sample_id (k : σ → Weight σ) :
    Derives (couple Eq) (.act k) (.act k) (couple Eq) :=
  couple_act (by rintro s _ rfl; exact Prob.Coupled.refl _)

/-- Pair sample results by a bijection chosen from the related inputs. -/
theorem rnd {k : σ → Weight σ} {l : τ → Weight τ}
    (e : ∀ s t, R s t → σ ≃ τ)
    (weights : ∀ s t (h : R s t) a, k s a = l t (e s t h a))
    (rel : ∀ s t (h : R s t), ∀ a ∈ Weight.support (k s), S a (e s t h a)) :
    Derives (couple R) (.act k) (.act l) (couple S) :=
  couple_act fun s t h => Prob.coupled_bijection (e s t h) (weights s t h) (rel s t h)

/-- Pair draws before writing them into the two stores. -/
theorem rnd_map {k : σ → Weight α} {l : τ → Weight β}
    {f : σ → α → σ} {g : τ → β → τ} (e : ∀ s t, R s t → α ≃ β)
    (weights : ∀ s t (h : R s t) a, k s a = l t (e s t h a))
    (rel : ∀ s t (h : R s t), ∀ a ∈ Weight.support (k s), S (f s a) (g t (e s t h a))) :
    Derives (couple R) (Prob.Cmd.draw k f) (Prob.Cmd.draw l g) (couple S) := by
  apply couple_act
  intro s t h
  have pair := Prob.coupled_bijection (R := fun a b => S (f s a) (g t b))
    (e s t h) (weights s t h) (rel s t h)
  exact pair.pushforward (f s) (g t) fun _ _ hab => hab

/-- Reorder two independent draws. The local obligation compares the final
stores for each pair of supported values. -/
theorem swap_samples (μ : Weight α) (ν : Weight β)
    {f : σ → α → σ} {g : σ → β → σ} {f' : τ → α → τ} {g' : τ → β → τ}
    (rel : ∀ s t, R s t → ∀ a ∈ Weight.support μ, ∀ b ∈ Weight.support ν,
      S (g (f s a) b) (f' (g' t b) a)) :
    Derives (couple R)
      (.seq (Prob.Cmd.draw (fun _ => μ) f) (Prob.Cmd.draw (fun _ => ν) g))
      (.seq (Prob.Cmd.draw (fun _ => ν) g') (Prob.Cmd.draw (fun _ => μ) f')) (couple S) := by
  apply seq_act
  apply act
  intro x y h
  simp only [Weight.outcome_bind, Weight.bind_assoc]
  apply Algebra.Weighted.Coupled.bind h
  intro s t st
  rw [Prob.bind_pushforward, Prob.bind_pushforward]
  exact Prob.coupled_swap_samples μ ν
    (f := fun a => g (f s a)) (g := fun b => f' (g' t b)) (rel s t st)

end RelOL.Generic.Derives
