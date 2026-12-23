# How Kuno checks an optimization

A sampler reads words from a tape. Its caller may supply a specific tape for replay, a finite buffer of independent words, or an unlimited independent source. This choice determines which transformations are legal.

The [researcher's guide](guide.md) works through a concrete input, the proof and the generated assembly. The [evidence audit](evaluation/audit.md) lists every generated entry and its proof coverage.

## Follow one replacement

[Word packing](../Kuno/Samplers/Packing.lean) replaces two reads with one. Suppose the first program returns the low halves of two words. Transposing the middle two halves of the input pair is a bijection. The replacement can now return the two halves of the first word. The caller sees the same distribution of pairs and the implementation consumes one fewer word.

1. **Specify the call.** The [contract](contracts.md) specifies legal initial stores, supplies and the visible part of each exit. For packing, a buffer must contain at least two words. Replay and public cursors can distinguish the entries.
2. **Prove the law.** Establish `Contract.Equivalent` directly, through a coupling, or through `Proves.sound`. A separate `Improves` result certifies expected word savings. [Choosing a proof method](proofs.md) explains when a private state invariant is necessary.
3. **Choose a schedule.** [Schedule edits](scheduling.md) change the implementation of the chosen sampler. The proof relates executions on a fixed tape. The scratch convention permits changes to dead, private frame cells.
4. **Compile.** [The compiler](compiler.md) produces a Kraken program and proves that a valid call decodes to the source result. The guarantee covers the checkpoint or return, cursor and visible buffers. The formal theorem ends at the Kraken semantics. Differential tests also exercise the printed and assembled code.

An unlimited supply is an idealized source. To use a finite provider, justify resumption, refill progress and the distribution of any state shared between calls. A timing improvement requires a separate [measurement](evaluation/README.md).

When a replacement changes the buffer layout, use [Schedule.Call and Schedule.Chain](../Kuno/Schedule.lean). Each call supplies an entry, an initialized store and a view of its result. A chain fixes the random supply and maximum number of caller data words. Consecutive steps must share the entire intermediate call. A downstream computation may use the common public reply. The [subset selector](samplers/subsets.md#choosing-with-a-memory-budget) uses this interface to change which part of the array holds the answer.

## Choose an import

| Import | Use it to |
|---|---|
| [`Kuno.Sampling.Notation`](../Kuno/Sampling/Notation.lean) | Write [named samplers](language.md#sampling-programs) with `open scoped Kuno.Sampling`. |
| [`Kuno.Sampling.Syntax`](../Kuno/Sampling/Syntax.lean) | Work directly with abstract draws and recover entries in the exact word fragment. |
| [`Kuno.Sampling.Semantics`](../Kuno/Sampling/Semantics.lean) | Interpret fresh draws, relate fragments and specify which results a caller sees. |
| [`Kuno.Sampling.Refinement`](../Kuno/Sampling/Refinement.lean) | Relate fragments by the conditional distribution of each side’s live state. |
| [`Kuno.Sampling.Context`](../Kuno/Sampling/Context.lean) | Check what surrounding code can read and [lift a local edit through a loop](proofs.md#reusing-a-local-proof). |
| [`Kuno.Sampling.Loops`](../Kuno/Sampling/Loops.lean) | Prove [private retries and grouped iterations](proofs.md#when-loop-iterations-do-not-line-up), including progress. |
| [`Kuno.Sampling.Cost`](../Kuno/Sampling/Cost.lean) | Prove [expected word savings](proofs.md#expected-word-savings) across sequences, branches, adaptive loops and private retries. |
| [`Kuno.Sampling.Cache`](../Kuno/Sampling/Cache.lean) | Serve an adaptive client from a uniform bit cache and account for refills. |
| [`Kuno.Sampling.Rules`](../Kuno/Sampling/Rules.lean) | Factor finite draws, solve a fallback distribution or skip a draw inside an interval. |
| [`Kuno.Sampling.Fusion`](../Kuno/Sampling/Fusion.lean) | Replace two draws by a packed rank and, for dependent bounds, a conditional fallback. |
| [`Kuno.Sampling.Lowering`](../Kuno/Sampling/Lowering.lean) | Replace bounded draws with checked retry loops and prove the output law and expected cursor. |
| [`Kuno.Sampling.Examples`](../Kuno/Sampling/Examples.lean) | Follow exact probability proofs and see when packing or delaying a draw is observable. |
| [`Kuno.Sampling.Digits`](../Kuno/Sampling/Digits.lean) | Prove the four-phase pair decoder optimal at every prefix length in the four-bit model. |
| [`Kuno.Sampling`](../Kuno/Sampling.lean) | Connect the sampler, finite replies and the Kraken x86-64 contract for every compiler plan. |
| [`Kuno.Lang.Syntax`](../Kuno/Lang/Syntax.lean) | Define entries and check slot initialization, buffer permissions and exit shapes. |
| [`Kuno.Lang.Execution`](../Kuno/Lang/Execution.lean) | Run a program on a tape or prove a big-step execution and its effects. |
| [`Kuno.Lang.Distributions`](../Kuno/Lang/Distributions.lean) | Interpret reads, relate finite input to refill and specify what a client observes. |
| [`Kuno.Rewrite`](../Kuno/Rewrite.lean) | Compose equivalences, transform tickets and bound the expected number of words. |
| [`Kuno.Logic`](../Kuno/Logic.lean) | Use relational rules to prove an equivalence or a saving. |
| [`Kuno.Completeness`](../Kuno/Completeness.lean) | Read the completeness arguments for commands and observation contracts. |
| [`Kuno.Compiler`](../Kuno/Compiler.lean) | Compile to Kraken and recover the exact source result for each tape. |
| [`Kuno.Schedule`](../Kuno/Schedule.lean) | Check edits, allocate registers and compose a rewrite with a schedule. |
| [`Kuno.Samplers`](../Kuno/Samplers.lean) | Load the sampler case studies. Import one file below for a particular algorithm. |
| [`Kuno.Applications.Database`](../Kuno/Applications/Database.lean) | Replace reservoir sampling with a row-ID join and preserve duplicate values in the result. |
| [`Kuno.Applications.Distributed`](../Kuno/Applications/Distributed.lean) | Share a shuffle across ranks and prove which rows are repeated or dropped. |
| [`Kuno.Applications.Graph`](../Kuno/Applications/Graph.lean) | Draw a uniform set of absent directed edges by looking up compressed positions in the graph complement. |
| [`Kuno.Applications.Tokens`](../Kuno/Applications/Tokens.lean) | Prune low scores before top-k and sample a token using a 53-bit cumulative table. |
| [`Kuno`](../Kuno.lean) | Load the whole library, including the handwritten x86-64 contracts. |

The language and per-tape compiler are independent of the case studies. The proof interfaces work without Kraken. The [import checker](../scripts/check-structure.py) checks those boundaries on every build of the test suite.

## Find a sampler

Start with [Programs](../Kuno/Samplers/Programs.lean) to run the shared entry points. The definitions live in the `Kuno.Lang.Programs` namespace. Read [Primitives](../Kuno/Samplers/Primitives.lean) for the corresponding mathematical operations on a single word or a list of words. The algorithm files collect the invariants, execution proofs and distributional guarantees.

| Algorithm | Where to read |
|---|---|
| Bounded integers | [Rejection](../Kuno/Samplers/Rejection.lean) proves the counting and retry laws. [Integers](../Kuno/Samplers/Integers.lean) applies them to modulo replacement and rank division. |
| Reusing randomness | [Recycling](../Kuno/Samplers/Recycling.lean) conditions on the full public history. [Packing](../Kuno/Samplers/Packing.lean) covers a pair of 32-bit outputs and its SIMD experiment. |
| Permutations | [Shuffle](../Kuno/Samplers/Shuffle.lean) goes from one swap through the checkpoint loop to uniform permutations and compiled execution. |
| Sampling without replacement | [Subset](../Kuno/Samplers/Subset.lean) relates reservoir sampling to Floyd. [Bitmap](../Kuno/Samplers/Bitmap.lean) replaces a linear scan. [Selection](../Kuno/Samplers/Selection.lean) proves a partial shuffle via the complementary reservoir and checks the choice and schedule against the caller’s budget. |
| Weighted choice | [Weighted](../Kuno/Samplers/Weighted.lean) compares cumulative and inverse tables. [Alias](../Kuno/Samplers/Alias.lean) proves the integer alias construction and lookup. |
| Speculative decoding | [Recovery](../Kuno/Samplers/Recovery.lean) compares independent, delayed and ranked recovery. It shares [cumulative search](../Kuno/Samplers/Cumulative.lean) with weighted choice. |

## Other entry points

- [Core](../Kuno/Core) contains weights, relations, the calculus, probability and retry costs. These definitions retain their `RelOL` names. The standalone pRelOL development remains on `main` at `694a0c3`.
- [Emit](../Kuno/Compiler/Emit.lean) generates assembly. The [compiler guide](compiler.md) maps each lowering step to its proof. The independent [handwritten kernels](../Kuno/X64/Kernels.lean) have their own [contracts](../Kuno/X64/Contracts.lean).
- [Tests](../tests) check declarations, proofs and generated code. [Evaluation](evaluation/README.md) covers the benchmark tools, client programs and archived measurements.
