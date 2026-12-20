# What does the logic buy us?

**All three approaches prove the four rewrites.** Given the same combinatorial witnesses, pRelOL saves three lines over direct Lean across the four cases. All three lines come from the subset proof. Direct Lean already handles weighted compression and ranked recovery in four lines each once it has a reusable lemma about marginal distributions.

The most useful result concerns the **caller**. Ranked recovery can change the joint distribution of the proposal and the emitted token. We proved a sufficient condition for revealing the proposal safely. If only one proposal value can reject, the caller can reconstruct the proposal from the acceptance bit and token.

## What was held fixed

A ticket is a uniform choice from a finite set. Each method proves the same distribution identities for tickets. The [common proof](../../bench/proofs/ProofStudy/Contracts.lean) connects them to the actual loops, refill policy and decoded Kraken results. Each method exports `compiled : Contracts`. At the start of this study all four production proofs used pRelOL.

| Rewrite | What the caller gets | What the proof author still supplies |
|---|---|---|
| [Paired shuffle](../../Kuno/Samplers/Shuffle.lean) | A uniform permutation of positions, observed through the final array under fresh refill | Split one rank into two choices, justify overlapping swaps and prove the permutation extension is bijective. |
| [Reservoir to Floyd](../../Kuno/Samplers/Subset.lean) | Completion and a uniform unordered subset under fresh refill | Mark the added member, handle collisions, complement the omitted set and match reservoir slots to labels. |
| [Weighted compression](../../Kuno/Samplers/Weighted.lean) | The same index under fresh refill | Prove positivity, size bounds, sorted prefixes and divisibility. Check that the compact inverse implements the reduced labels. |
| [Ranked recovery](../../Kuno/Samplers/Recovery.lean) | The acceptance bit and token jointly, with the target token histogram | Balance the tables, exchange the rejected rank with the independent ticket, prove the exchange is invertible and show both outputs agree. |

Shuffle and subset retain the exact decoded checkpoint, array and cursor for each implementation on every finite tape and valid schedule. Weighted choice retains each entry’s own finite answer, including exhaustion. Recovery retains the exact machine reply for every legal input ticket. The cross-program equalities use the observations in the table. The comparison uses linear Floyd and prepared recovery tables.

## Proof size and checking time

Each cell gives **theorem lines / median kernel milliseconds**. The first four rows count only the proof that changes with the method.

| Case | [Direct Lean](../../bench/proofs/ProofStudy/Direct.lean) | [pRelOL](../../bench/proofs/ProofStudy/Relational.lean) | [Equational](../../bench/proofs/ProofStudy/Equational.lean) |
|---|---:|---:|---:|
| Shuffle | 11 / 0.390 | 11 / 0.454 | 11 / 0.372 |
| Subset | 20 / 1.105 | 17 / 1.027 | 17 / 0.937 |
| Weighted | 4 / 0.116 | 4 / 0.068 | 5 / 0.108 |
| Ranked | 4 / 0.154 | 4 / 0.140 | 5 / 0.133 |
| **Four cases** | **39 / 1.766** | **36 / 1.701** | **38 / 1.549** |
| New reusable theorems | 8 / 0.447 | 4 / 0.132 | 18 / 0.718 |
| **Cases plus new theorems** | **47 / 2.219** | **40 / 1.832** | **56 / 2.269** |

The four proof terms contain 2,099, 1,607 and 1,519 expression nodes respectively. Including the new helper proofs brings the counts to 2,559, 1,775 and 2,376. The prototype also declares a nine-line inductive type outside the theorem counts.

- **Direct Lean** uses `uniformImage` for a bijection and `marginal` to forget a nonempty independent coordinate. The latter handles Floyd growth, compression and recovery.
- **pRelOL** uses the existing [`Draws.of_equiv`, `Draws.sound` and `Draws.divide`](../../Kuno/Logic.lean). The new `continueDraw` lemma passes the coupled result to a common continuation.
- **Equational** has three constructors for renaming, dropping an independent coordinate and composition. `Rewrite.sound` interprets them as equalities of distributions. `erase` and `bind` are derived.

These are incremental costs given the existing library. Eleven selected shared theorems alone account for 169 lines, including 27 for the reservoir slot permutation. The [results](../../bench/results/proof-study/summary.csv) list them individually. Other common work includes constructing the bijections, the retry limit, compiler correctness and the 19-line `Proofs.compiled` argument.

## Changing the observation

The [counterexamples](../../bench/proofs/ProofStudy/Observations.lean) exhibit an event with positive probability on one side and zero on the other. A difference on a single shared input would be insufficient to establish this.

| New observation | Distinguishing event |
|---|---|
| Shuffle refill after one word | On three positions the paired version finishes with word 1. The single version always needs another word. |
| Order of selected positions | For two of three positions, reservoir ticket 0 produces `[2,1]`. No pair of accepted Floyd tickets does. |
| Weighted exhaustion after one word | Compress weights `[3,9]` to `[1,3]`. Word 0 is rejected at bound 12. Bound 4 accepts every 64-bit word. |
| Recovery proposal | With draft `[1,1,0,0]` and target `[0,0,1,1]`, independent recovery can reject proposal 0 and emit 3. Ranked recovery cannot produce this pair. |

The four witness theorems take 5, 2, 4 and 2 lines respectively, using the existing subset order lemma. Checking that the weighted example is valid takes six more. A common support argument and its application to all four cases take 14 lines. Each method needs **two more lines total** to rule out the four claims. Both proof systems use soundness to turn a proposed derivation into the contradicted distribution equality.

For a **valid stronger recovery contract**, assume at most one row has draft mass exceeding target mass. Acceptance identifies the proposal with the output. Rejection identifies it with the unique possible rejecting row. The 15-line `matchPublic` proof establishes this shared fact. The new `publicProposal` proofs take 4, 5 and 5 lines respectively. This condition is sufficient. The study does not claim necessity.

## Reproduction

```sh
python3 bench/proofs/run.py --check
python3 bench/proofs/run.py --report bench/results/proof-study
python3 bench/proofs/run.py --output .lake/build/proof-study
```

The [audit](../../bench/proofs/CheckProofs.lean) checks the contracts, standard axioms and proof dependencies. It rejects reuse of a sibling proof or the production ticket answers. Direct Lean and the prototype must avoid pRelOL derivations. The relational proofs must reach both ticket fusion and soundness. The [repository checks](../../scripts/check.sh) run the audit and one replay per theorem.

The [recorded run](../../bench/results/proof-study/run.json) used Lean 4.37.0 on Darwin arm64. The archive is frozen at `df37765`. Phase 17b changed the library and runner, so reporting this older run on the current checkout flags the different source fingerprint. After one warmup, the [runner](../../bench/proofs/run.py) checks 47 theorem declarations over 47 rounds, rotating the starting declaration each round. Each check adds a freshly named copy to the same immutable kernel environment and discards the extension. A group time is the median of per-round sums. The CSV includes quartiles. Lines span the theorem declaration through its proof. Nodes count allocated Lean expressions in the proof value, respecting sharing within each declaration.

Kernel replay excludes imports, elaboration, tactic search and checking already imported dependencies. It gives no measurement of author time, agent tokens or sampler performance. All four rewrites factor through finite tickets. They give little evidence about the relative cost of discovering a coupling or relating two stateful loops directly. [Phase 17b](../proofs.md) adds an adaptive recycling loop and records the interface decision.
