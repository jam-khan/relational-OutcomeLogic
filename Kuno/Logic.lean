import Kuno.Logic.Adaptive
import Kuno.Logic.Alias
import Kuno.Logic.Completeness
import Kuno.Logic.Kernels
import Kuno.Logic.ModMul
import Kuno.Logic.Recovery
import Kuno.Logic.Shuffle
import Kuno.Logic.Subset.Refill
import Kuno.Logic.WordCost

/-!
# Relational sampler proofs

Import `Kuno.Rewrite` for equality of observable laws and expected word savings.
This import adds the pRelOL source rules, contract metatheory, expected-word
bounds, ticket compression, permutations, uniform subsets, and ranked recovery
without the Kraken backend.
Import `Kuno` for the scheduling and machine-correctness results as well.
-/
