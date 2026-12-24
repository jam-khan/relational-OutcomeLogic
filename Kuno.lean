import Kuno.Applications.Database
import Kuno.Applications.Distributed
import Kuno.Applications.Graph
import Kuno.Applications.Tokens
import Kuno.Completeness
import Kuno.Samplers
import Kuno.Sampling
import Kuno.X64.Contracts

/-!
# Kuno

Import Kuno.Rewrite for observable laws, Kuno.Logic for relational rules,
Kuno.Compiler for per-tape compilation or Kuno.Schedule for checked schedules.
Kuno.Sampling.Semantics interprets abstract draws under fresh input.
Kuno.Sampling.Refinement relates fragments carrying private random state.
Kuno.Sampling.Context checks which slots the surrounding program can read.
Kuno.Sampling.Fusion proves local bounded-draw optimizations using Kuno.Sampling.Rules.
Kuno.Sampling.Transforms moves draws, compresses weighted choices and specializes division.
Kuno.Sampling.Schedule generates and certifies local edits under fresh input.
Kuno.Sampling.Compilation checks sampler and machine recipes together.
Kuno.Sampling.Loops proves private retries and grouping of guarded iterations.
Kuno.Sampling.Cost carries word charges and amortized savings across boundaries.
Kuno.Sampling.Cache verifies bit reuse and carries private ranks across loop visits.
Kuno.Sampling.Digits demonstrates a sampler carrying a rank across four phases.
Kuno.Sampling.Lowering turns sampling programs into checked word programs.
Open scoped Kuno.Sampling for named sampler declarations. Kuno.Samplers
collects the executable samplers. This import adds the applications,
the completeness theorems and the handwritten x86-64 kernels.
-/
