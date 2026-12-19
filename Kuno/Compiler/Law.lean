import Kuno.Compiler.Decode
import Kuno.Lang.Pair

/-! A common observation for the pRelOL semantics and the generated functions. -/

namespace Kuno.Compiler

open Lang Lang.Programs RelOL RelOL.Prob

/-- A total tape specification determines both the pRelOL finite input law
and the machine answer on each tape representable by the caller. -/
theorem finite_correct {g : Shape} (f : Entry 64 g) (fit : TagsFit g) (s : Store 64 g)
    (out : Tape 64 → Result 64)
    (run : ∀ xs, ∃ t, Exec f.body { store := s, tape := xs } t ∧ t.result = out xs) :
    (∀ k, finiteLaw f.body s k = pushforward out (iid (uniform (2 ^ 64)) k)) ∧
    ∀ xs, Implements f { store := s, tape := xs } (out xs) := by
  refine ⟨fun k => finiteLaw_of_exec _ _ k _ run, fun xs => ?_⟩
  obtain ⟨t, ht, eq⟩ := run xs
  rw [← eq]
  exact implements_of_exec f fit ht

/-- Removing the rank division preserves the entire decoded machine result.
The two compilations need not share a layout or use equal workspaces. -/
theorem rank_fused (s : Store 64 pairSig) (h : Pair.Valid s) :
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Implements (rank 64) { store := s, tape := xs } (out xs) ∧
             Implements (fused 64) { store := s, tape := xs } (out xs)) ∧
      ∀ k, finiteLaw (rank 64).body s k = pushforward out (iid (uniform (2 ^ 64)) k) ∧
           finiteLaw (fused 64).body s k = pushforward out (iid (uniform (2 ^ 64)) k) := by
  have fit : TagsFit pairSig := by unfold TagsFit; decide
  choose t u ht hu eq using fun xs => Pair.rank_fused { store := s, tape := xs } h
  let out := fun xs => (t xs).result
  obtain ⟨lr, mr⟩ := finite_correct (rank 64) fit s out (fun xs => ⟨_, ht xs, rfl⟩)
  obtain ⟨lf, mf⟩ := finite_correct (fused 64) fit s out (fun xs => ⟨_, hu xs, (eq xs).symm⟩)
  exact ⟨out, fun xs => ⟨mr xs, mf xs⟩, fun k => ⟨lr k, lf k⟩⟩

end Kuno.Compiler
