import Kuno.Samplers.Shuffle
import Kuno.Samplers.Subsets.Reservoir
import Kuno.Samplers.Weighted.Tables
import Kuno.Samplers.Recovery

/-!
The four local goals contain no proof-system predicate. All entrants must discharge
them before they can use the same loop, refill, and decoded machine arguments.
-/

namespace Kuno.Study
open RelOL RelOL.Prob Logic Lang Lang.Programs Compiler Schedule
open scoped ENNReal

open Weighted in
def WeightedLaw : Prop := ∀ {a : Table} {m d : ℕ}, Blocks a m d →
  pushforward (fun i : Fin (m*d) => label a d (i.val / d)) (flat _) =
    pushforward (fun j : Fin m => label a d j) (flat _)

open Speculative in
def RankedLaw : Prop := ∀ {q p : ℕ → ℕ} {n : ℕ}
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i),
  pushforward (independent bal) (flat (Ticket q p n)) =
    pushforward (ranked bal) (flat (Decision q n))

structure Proofs : Prop where
  shuffle : Shuffle.Laws
  subset : Subset.Laws
  weighted : WeightedLaw
  ranked : RankedLaw

-- Universal quantification covers both single and paired implementations,
-- including the scheduled multiplication variant.
open Shuffle in
def ShuffleContract : Prop := ∀ {duo fast : Bool} (artifact : Artifact (kernel duo fast))
    {a : Rows}, a.size < M →
  (∀ xs, Returns artifact ⟨1,a⟩ xs) ∧
  (⨆ k, Weight.bind (pushforward (outcome duo ⟨1,a⟩) (iid (uniform M) k)) delivered) =
    uniformRows a

open Subset in
def SubsetContract : Prop := ∀ {f : Bool} (artifact : Artifact (kernel f))
    {n : ℕ} {b : Data}, n < M → b.length ≤ n →
  (∀ xs, Returns artifact n b xs (answer f n b xs)) ∧
  (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
    (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length)

open Weighted in
def WeightedContract : Prop := ∀ {a : Table} {m d : ℕ}, Blocks a m d →
  let b := compact a m d
  (∀ xs, Implements weighted { store := input a (m*d), tape := xs }
      (answer a (m*d) (fun i => label a d (i / d)) xs) ∧
    Implements Tuned.inverse { store := input b m, tape := xs } (answer b m (label a d) xs)) ∧
  pushforward Result.control (freshLaw weighted.body (input a (m*d))) =
    pushforward Result.control (freshLaw Tuned.inverse.body (input b m))

open Speculative in
def RankedContract : Prop := ∀ {m : Buffers} {q p : ℕ → ℕ} {n : ℕ}, Tables m n q p →
    ∀ (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i), excess p q n < 2 ^ 64 →
  (∀ t : Ticket q p n, Implements speculative (input m t.1 t.2.1 t.2.2)
    (reply m.toArray (independent bal t))) ∧
  (∀ d : Decision q n, Implements Tuned.rankedSpec (rankedInput m q p n d.1 d.2)
    (reply (rankedTables m q p n).toArray (ranked bal d))) ∧
  pushforward (independent bal) (flat (Ticket q p n)) =
    pushforward (ranked bal) (flat (Decision q n)) ∧
  pushforward (rankedReport bal) (flat (Decision q n)) =
    fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i)

def Contracts := ShuffleContract ∧ SubsetContract ∧ WeightedContract ∧ RankedContract

theorem Proofs.compiled (proofs : Proofs) : Contracts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro duo fast art a fit
    exact ⟨Shuffle.machine art fit (by change 1 < Shuffle.M; decide),
      (Shuffle.limit duo a).trans (proofs.shuffle.uniform_finish duo a fit)⟩
  · intro f art n b fit le
    exact ⟨fun xs => Subset.machine art (Subset.execute f fit le xs),
      proofs.subset.limit f fit le⟩
  · intro a m d h
    refine ⟨fun xs => ⟨Weighted.implementation h.source xs,
      Weighted.implementation h.target xs⟩, ?_⟩
    have eq := congrArg (pushforward (fun i => Weighted.tag (some i))) (proofs.weighted h)
    rw [pushforward_pushforward, pushforward_pushforward] at eq
    exact (Weighted.fresh h.source).trans (eq.trans (Weighted.fresh h.target).symm)
  · intro m q p n tables bal fit
    obtain ⟨src, dst⟩ := Speculative.ranked_implementations tables bal fit
    have eq := congrArg (pushforward Prod.snd) (proofs.ranked bal)
    rw [pushforward_pushforward, pushforward_pushforward] at eq
    exact ⟨src, dst, proofs.ranked bal, eq.symm.trans (Speculative.law bal)⟩

end Kuno.Study
