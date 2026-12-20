# Probabilistic Relational Outcome Logic

This Lean 4 library compares two programs by relating their entire sets of results or discrete output weights.
A single assertion can separate success from failure, track the mass of each branch and relate the results within it.
The same command rules work for nondeterministic and probabilistic programs.

## One proof

Both programs sample from `k`. One branch keeps the sample. The other adds 1 on the left and 2 on the right.
`oplus` records a separate relation for each branch. Here `choice` adds weights without normalizing.

```lean
import RelationalOutcomeLogic.Logic
open RelOL

example (k : ℕ → Weight ℕ) :
    Generic.Derives (Generic.couple Eq)
      (.seq (.act k) (.choice .skip (.assign (· + 1))))
      (.seq (.act k) (.choice .skip (.assign (· + 2))))
      (Generic.oplus (Generic.couple Eq) (Generic.couple fun x y => x + 1 = y)) := by
  rol_seq (Generic.couple Eq) <;> rol_vcg
```

[Soundness](RelationalOutcomeLogic/Generic/ProofSystem.lean) (`Derives.sound`) turns a command proof into a valid semantic judgment.
[Relative completeness](RelationalOutcomeLogic/Generic/Completeness.lean) (`derives_iff_quad`) gives the converse for iteration models with arbitrary semantic assertions.

## Ten case studies

| Study | What the proof establishes |
| --- | --- |
| [Speculative decoding](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean) | History-dependent draft widths preserve the target law. A width limit gives a work bound. |
| [Parallel sampling](RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Case.lean) | Launch-order commitment preserves the population law and bounds wasted work. |
| [Early-exit search](RelationalOutcomeLogic/Examples/Probability/Search.lean) | Stopping at the first hit preserves the answer. Reusing one draw changes failure probabilities. |
| [Rejection sampling](RelationalOutcomeLogic/Examples/Probability/RejectionSampling.lean) | Two loops agree on the joint law of the result and retry count. |
| [Prefetching](RelationalOutcomeLogic/Examples/Probability/Prefetching.lean) | Hidden retries preserve output histories under a positive success probability. |
| [Expert capacity](RelationalOutcomeLogic/Examples/Probability/ExpertCapacity.lean) | Random shard quotas recover global uniform selection. Fixed quotas can bias the joint law. |
| [Rollout filtering](RelationalOutcomeLogic/Examples/Probability/RolloutFiltering.lean) | Each prompt’s pass rate determines its share of retained groups. |
| [Top-p sampling](RelationalOutcomeLogic/Examples/Probability/NucleusSampling.lean) | The pivot sampler returns the nucleus law with a bound on expected passes. |
| [Dropout replay](RelationalOutcomeLogic/Examples/Probability/DropoutReplay.lean) | Replaying saved random tape intervals preserves the mask trace and stream position. |
| [Importance correction](RelationalOutcomeLogic/Examples/Probability/ImportanceCorrection.lean) | In the rollout example, a clipping cap of at least 3/2 exactly repairs the bias. |

[Kuno](docs/kuno-language.md) [proves sampler optimizations](docs/kuno-rewrites.md) under explicit [observation contracts](docs/kuno-observations.md) using [distribution equalities](docs/kuno-proof-interface.md) or [derived pRelOL rules](docs/kuno-logic.md). Its [x86-64 compiler](docs/kuno-compiler.md) preserves results, checkpoints, cursors and buffer writes on each tape under Kraken’s semantics. An [offline tuner](docs/kuno-plans.md) selects [verified schedules](docs/kuno-schedules.md) per entry. Examples include [integer speculative decoding](docs/kuno-ports.md), [shuffling data-loader epochs](docs/kuno-shuffle.md) and [sampling validation rows without replacement](docs/kuno-subsets.md). The [roadmap](docs/kuno-roadmap.md) links the [x86-64 models](docs/kuno-cross.md) and [weighted choice and recovery measurements](docs/kuno-choices.md).

Run `lake exe cache get` on a fresh checkout, then `./scripts/check.sh`.
See the [proof walkthrough](docs/walkthrough.md), [case studies](docs/case-studies.md) and [theorem index](docs/theorem-index.md).
