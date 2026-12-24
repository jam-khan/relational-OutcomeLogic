# What a Kuno rewrite must prove

**The public contract is equality of observed distributions.** A proof can establish the equality directly, construct a coupling, or use pRelOL and apply soundness. Kuno keeps the existing weighted semantics and Kraken compiler.

## Using the interface

Choose the admissible inputs and the public result in a [contract](contracts.md). For each permitted store and randomness supply, `I.Equivalent a b` compares the two exit laws after applying `I.observe`. It includes the probability of termination. For programs with different input representations, compare the two projected laws with their respective input encodings.

[`Kuno.Rewrite`](../Kuno/Rewrite.lean) supports the following steps.

- Compose replacements under a fixed contract with `trans`. Apply `map` to hide more fields or `bind` to feed the reply to a randomized continuation. The continuation receives only the public reply.
- Use `transcript` for bounded adaptive callers with independent supplies. Carry a separate invariant if later requests use hidden randomness from an earlier call.
- Use `reindex` for a permutation of uniform tickets and `ticket_eq` to discard an independent nonempty coordinate. `Equivalent.ofCoupling` accepts a joint distribution whose paired replies agree.
- For a word saving, prove `Improves` with a normalized source and finite expected cost. `Improves.ofCoupling` turns a pathwise cursor bound into an expected saving. `Improves.trans` adds savings.

For example, drawing a ticket below $md$ and dividing by $d$ gives the same label distribution as drawing below $m$. The remainder is the discarded coordinate.

```lean
import Kuno.Rewrite
open Kuno.Logic RelOL.Prob

example (m d : ℕ) (hd : 0 < d) (label : ℕ → ℕ) :
    pushforward (fun i : Fin (m * d) => label (i.val / d)) (flat _) =
      pushforward (fun j : Fin m => label j) (flat _) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ticket_eq (C := Fin d) finProdFinEquiv.symm (fun _ => rfl)
```

Moving from accepted tickets to [finite weighted calls](../Kuno/Samplers/Weighted.lean) still requires equal rejection probabilities when refill requests are visible. With independent unlimited refill and a private cursor, `fresh_equivalent_of_law` needs only valid tables and the ticket equality.

[`Rule.ofEquivalent`](../Kuno/Schedule.lean) exports the finite cases to the scheduler with the same input restrictions. A [pRelOL proof](logic.md) reaches this interface through `Proves.sound`. A scheduled implementation must still meet the compiler’s per-tape guarantee. The [checks](../tests/DerivationGate.lean) exercise both routes and reject word packing with a public cursor or an undersized buffer.

## Choosing an invariant inside a sampler

For [fresh input](language.md#when-one-side-already-holds-the-next-answer), choose the simplest description that still explains how each program will use its private state.

| What the prefix establishes | Proof interface |
|---|---|
| A relation on pairs of concrete states | Use `Relates`. The theorem `relates_iff_refines` identifies this case with pairs of point masses. |
| The distribution of the implementation state given the reference state | Use `Boundary.reconstruct`. The reference fixes the abstract transition, leaving one equation to prove. |
| A distribution on each side given a shared index | Use `Refines` with both rows. Check the two equations at each legal index and compose with `Refines.seq`. |

For example, consider two independent fair bits returned as $(x,y)$. Stop after one draw on each side. The first sampler knows $x$, the second knows $y$. For any fixed $x$, even a randomized choice of $y$ on the right leaves its next $x$ fair. This rules out one-sided reconstruction at this cut. Keeping both first draws private and uniform lets the proof exchange the order of the draws. The [Lean tests](../tests/SamplingGate.lean) prove both statements.

[`Refines.exists_iff_quad`](../Kuno/Sampling/Refinement.lean) connects this method to pRelOL. A shared transition exists exactly when every common mixture of input rows becomes a common mixture of output rows. This characterization concerns these boundary assertions. It says nothing about finding an invariant automatically.

### Reusing a local proof

The [dependent pair](language.md#fusing-draws-when-the-second-bound-changes) is a useful test of locality. The surrounding program enables the loop conditionally, stores each pair in a buffer and stops on a sampled zero. It observes both the count and the entire buffer, including the unwritten suffix.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling Kuno.Sampling.Examples

example (k : Nat) (hk : 0 < k) (fit : 3 * k < 2 ^ 4) :
    Batch.reference ≃[Batch.live] Batch.optimized k := by
  kuno_fuse

def batched := collectPairs.optimize
  [.find "loop" .loop, .find "pair" (.draw collectPairs.slots.x),
   .fuse "pair" 5, .group "loop"]

example : (Contract.closed (fun _ => True)).Equivalent collectPairs batched.target :=
  batched.correct
```

`a ≃[L] b` requires agreement on control, all memory and the live slots in $L$ while the program is running. It establishes the same agreement on exit. The prefix can be randomized. Both sides must agree on each surrounding guard.

The [scheduler](scheduling.md#scheduling-a-sampler) constructs the replacement and its proof together. At each focus, `Relates.atDemand` takes a local theorem and restricts the required input agreement to the slots the source actually reads. The enclosing loop uses [backwards liveness](../Kuno/Sampling/Context.lean) to compute the invariant. For two explicitly written trees, `kuno_context` still lifts a supplied local proof. Use `kuno_frame` for one unchanged fragment. `Relates.protect` carries a relation on an untouched slot or whole buffer.

The [tests](../tests/SamplingGate.lean) check three ways a proof can go wrong. Writing the saved rank into the buffer exposes a private value. A zero bound faults even when its destination is dead. An assignment can feed the next loop iteration after appearing unused in the current one. The loop analysis therefore includes reads on the back edge.

### Where the probability argument lives

- [`Draw.factor` and `Draw.label_mass`](../Kuno/Sampling/Rules.lean) turn one preimage count into a private uniform offset and a public label law. The weighted table in `Examples.Table` includes a label of weight zero.
- `Draw.residual` equates the direct and fallback masses with the target at every output. `Draw.fallback_iff` solves for a common fallback probability when the tail is nonempty. `Draw.recycle` proves that an ordinary redraw suffices for complete blocks of the same size. [Weighted recovery](language.md#recovering-a-weighted-answer-after-rejection) illustrates why a different fallback can be necessary.
- [`Fusion.dependentOn`](../Kuno/Sampling/Fusion.lean) connects that calculation to the word operations. The second bound may depend on the first answer and other live inputs. It must remain positive at every reachable first answer and ignore the overwritten destination and both scratch slots. Use `kuno_fuse` on explicit commands or abbreviations. It handles independent packing and the bound $x+1$ automatically. Other dependent bounds leave a positivity goal.
- Use `Refines.ofCases` when conditioning changes a private law. Only positive-weight cases need proofs. Use `Refines.change` to change the exit representation on both sides. `Refines.loop` requires the shared index to determine the guard on each row’s support. A cached-bit loop exercises all three ideas in the [sampling tests](../tests/SamplingGate.lean).

The following counts separate reusable proofs from their applications. Each count includes the nonblank lines after `:= by` in the named declarations, excluding the statements. These are selected proof bodies, so they omit definitions and supporting lemmas.

| Proof task | Declarations | Lines |
|---|---|---:|
| Draw calculation | `Draw.fuse`, `residual`, `blocks`, `recycle` | 47 |
| Word arithmetic and state updates | `unpack`, `after_pack`, `cutoff`, `after_spend`, `successor_value`, `successor` | 75 |
| Compute expected words | `tail_mean`, `fuse_words`, `separate_words` | 34 |
| Connect arithmetic to the draw rule | `Fusion.dependentOn` | 19 |
| Close the standalone program | `fusedWith_closed` | 5 |
| Prove the local edit for a symbolic factor | `Batch.optimize` | 1 |
| Connect the compiler and instantiate the 64-bit example | `Contract.Equivalent.compiled`, `fused_compiled` | 12 |

The [dependency check](../tests/DerivationGate.lean) verifies that the standalone and loop proofs both use the same local fusion theorem. Neither proof relies on the six-outcome calculation for the four-bit example. The main cost in this example is proving the effects of division and writes on the live state.

## When loop iterations do not line up

Use [`Cmd.run_group`](../Kuno/Sampling/Loops.lean) for two consecutive visits with the same body. It checks the guard again **after** the first visit. The [grouped shuffle](../Kuno/Sampling/Examples.lean) reads the modified array on the second swap and leaves an odd final swap alone. Grouping by itself preserves the complete fresh state distribution, including the cursor, faults and possible divergence. To optimize the grouped body, apply `Relates.groupLeft` followed by the ordinary loop and local replacement rules. The [tests](../tests/SamplingGate.lean) combine grouping, dependent fusion, buffer writes and a sampled stop flag.

### Caching across visits

[`Prefetch.step`](../Kuno/Sampling/Cache.lean) replaces two guarded visits by a single packed draw and a private answer. The first visit may itself sample, write a buffer, fault or diverge. The proof moves the independent draw across this computation with `Draw.move`. The live frame keeps the cached answer hidden and `Relates.protect` shows that it survives unchanged. The updated guard determines whether to consume it or discard it.

[`collectCached`](../Kuno/Sampling/Examples.lean) tests a harder case. The first visit uses the sampled `x` to choose the range of `y`, writes both answers to the buffer and may stop on `y = 0`. The cache holds one of five ranks for a possible second draw below three. `Prefetch.recycle_loop` uses `Fusion.spend_saved` and `Draw.recycle` to justify the fallback conditional on reaching that visit. The fallback can itself reject words. This example certifies the law without assuming the optimization saves work.

For a client that consumes no other words, let $d$ be the expected word cost of one draw, including retries. When a packed pair costs at most $d$, [`Prefetch.work`](../Kuno/Sampling/Cache.lean) proves $2W_{\text{pair}} \le W_{\text{source}}+d$. The extra $d$ covers the last unused answer. The proof follows finite loop approximations, so a bound on the number of visits is unnecessary.

In [`bitRun`](../Kuno/Sampling/Examples.lean), each continuing visit writes a fair bit and stops on zero. One draw costs one word. The source terminates almost surely and uses at most two words in expectation. Applying the pair theorem twice gives $4W_{\text{four}} \le W_{\text{source}}+3$. The theorem `fourBits_lower` connects this bound to the final word cursors of the two lowered programs under independent refill. The [compiler tests](../tests/CompilerGate.lean) separately check the exact finite behavior of each generated program in Kraken against a bit-by-bit oracle.

### The selected procedure

[`Artifact.correct`](../Kuno/Sampling/Compilation.lean) ties three statements to the **same** function from a finite tape to a reply.

1. On every finite tape the lowered program has an execution. For a valid call and a well-formed layout, the selected Kraken procedure decodes to that reply, including the cursor, partial writes and any exhaustion request. The machine proof uses the full-frame or scratch convention chosen in the recipe.
2. With independent refill, completed replies agree with the original sampler on control and all memory. The exact finite reply belongs to the optimized sampler. A fixed tape can distinguish the two algorithms.
3. If the source has total mass one, the expected cursor of completed replies equals the optimized program's word charge. [`bitKernel_correct`](../Kuno/Sampling.lean) uses this equality to transfer the four-bit bound to the scheduled procedure.

The [progress check](../Kuno/Sampling/Lowering.lean) examines the lowered word tree. A read shortens the remaining tape or stops the call. A return stops it. A sequence needs one such component and a branch needs both arms to guarantee progress. Each loop body must make progress and all its nested loops must pass. The proof uses induction on remaining tape length, including tapes on which every draw rejects. A deterministic loop can terminate without reading input. Use `Artifact.correctOfTotal` with a separate termination proof in that case. A proof of finite-tape termination alone gives no guarantee of almost-sure termination under fresh refill.

### A reference step can require unbounded private retries

A [round](../Kuno/Sampling/Loops.lean) describes one visit starting with a distribution over concrete states. From phase $a$, let $B(a)$ give the unconditional weights of immediate exits and $T(a)$ give the weights of continuing to each next phase. To justify a target law $F$, prove the following.

1. Establish the initial phase distribution and the active guard. Prove the round equation for every continuation. It must reconstruct the next phase, including any saved randomness the next iteration can read.
2. Check $F(a)=B(a)+\sum_b T(a,b)F(b)$ at every phase.
3. Prove that the pending mass becomes arbitrarily small. A decreasing rank, a uniform chance of leaving each round, or such a chance within a fixed block of rounds suffices.

`Refines.resolveRight` turns these facts into an ordinary refinement. Without progress the recurrence alone is ambiguous. A loop with no exits that always repeats its state satisfies the recurrence for every $F$, yet has zero exit mass. `Resolve.Round.limit` still describes its actual semantics.

The [one-third coin](language.md#retrying-with-a-private-phase) changes which bit it returns after rejection. A more demanding example, [`Digits.dependent`](../Kuno/Sampling/Digits.lean), carries a uniform rank between four phases. The six weights of the dependent pair start at $(6,3,3,2,2,2)/18$. On each four-bit word the decoder commits complete tickets to each answer and carries the unassigned tickets into the next phase. A fresh restart would lose their unequal weights.

| Words read | Prefixes | Pending with 2A fusion | Pending with the four-phase decoder |
|---|---:|---:|---:|
| 1 | 16 | 4 | 4 |
| 2 | 256 | 6 | 3 |

The [tests](../tests/SamplingGate.lean) enumerate the decoder through four words. `Digits.prefix_mass` proves that after $n$ words the pending probability is the current phase width divided by $16^n$. The widths start at one and then repeat four, three, two. The decoder uses a natural-number ticket up to 63. Its proof covers the executable transition function and fresh loop kernel. The named coin and shuffle also run through Kuno’s word lowering.

## Expected word savings

A bounded draw counts once in the source. Lowering may read several words before accepting. For $M=2^w$ and a positive bound $m$, each trial accepts $M-(M\bmod m)$ of the $M$ inputs. Its mean cost is $W(m)=M/(M-(M\bmod m))$ words. A stopped command or a zero-bound fault reads nothing.

Use [`Program.words`](../Kuno/Sampling/Cost.lean) to sum these charges. A sequence pays for the second command on the outcomes of the first. A branch pays only for the chosen arm. A loop takes the limit of finite accumulated charges, so an infinite loop that reads once per iteration costs infinity even though it has no exit cursor. [`Program.lower_words`](../Kuno/Sampling/Lowering.lean) identifies the expected physical cursor with this sum for a call of mass one. To claim a saving via `Contract.Equivalent.improves`, also prove that the reference cost is finite.

### A worked comparison

All three variants below have the same joint distribution of $(x,y)$ with independent four-bit words and private refills. The first draw chooses $x$ below three, and $y$ is uniform below $x+1$.

| Implementation | Mean physical words | Still pending after two words | Proof covers |
|---|---:|---:|---|
| Two draws | 94/45 ≈ 2.08889 | 21/256 | Lowered entry |
| Factor-five fusion | 287/225 ≈ 1.27556 | 6/256 | Lowered entry |
| Four-phase decoder | 1723/1365 ≈ 1.26227 | 3/256 | Transition function and loop kernel |

For [fusion](../Kuno/Sampling/Fusion.lean), pay $W(3k)$ once. When the second bound is $m$, only the last $k\bmod m$ of the $k$ offsets need a redraw. Average the extra charge $(k\bmod m)W(m)/k$ over the three possible bounds. The choice of factor depends on width. At 64 bits, six fits and divides into complete blocks for all three bounds. [`six_compiled`](../Kuno/Sampling.lean) proves that the completed Kraken replies cost exactly $2^{64}/(2^{64}-16)$ words in expectation.

[The decoder](../Kuno/Sampling/Digits.lean) halves the two-word tail relative to factor five. The improvement in the mean is only $272/20475$ words, about **1.04%**. To prove optimality, fix a label of probability $p$. At depth $n$ each resolved prefix commits mass $16^{-n}$, so at most $\lfloor 16^n p\rfloor$ prefixes can have committed to this label. The decoder attains the resulting pending bound at every depth. Summing all tails lower-bounds the expected reads of any deterministic decoder starting without private entropy and using only independent four-bit words. This argument places no bound on runtime.

### Credit across repeated requests

[`Amortized`](../Kuno/Sampling/Cost.lean) adds one inequality to a refinement. On each row, check

$$
  C_{\mathrm{opt}} + s + \mathbb E_K[\Psi] \le C_{\mathrm{ref}} + \Phi.
$$

Here $s$ is the claimed saving, $K$ is the shared transition, and $\Phi,\Psi$ are incoming and outgoing credit. Sequence two proofs using the same intermediate credit. Its expectation must be finite to cancel it. A loop accumulates savings over actual visits. [`Amortized.improves`](../Kuno/Sampling/Lowering.lean) deducts the initial credit when certifying a physical saving on lowered entries.

For example, the [bit cache](../Kuno/Sampling/Cache.lean) keeps a uniform quotient after returning a low bit. With $j$ bits left, use credit $(w-1-j)/w$ and save $(w-1)/w$ per request. Starting empty, $n$ requests cost exactly $\lceil n/w\rceil$ words. A caller stopping on past replies pays at most $(\mathbb E[N]+w-1)/w$ words when the expected request count is finite. The first request still costs one word. These are kernel proofs for a mathematical cache.

```lean
import Kuno.Sampling.Cache
open Kuno.Sampling

example : Cache.batch (fun (n : Nat) _ => n + 1) 65 ((0, (0 : Fin 64)), 0) = 2 := by
  norm_num [Cache.empty_words]
```

## Why this interface

In the [four ticket comparisons](evaluation/proof-study.md), pRelOL saved three theorem lines across four rewrites. The equational prototype required another certificate language for almost the same local obligations. It remains in the benchmark. We also tested a loop in which the caller’s earlier replies determine how the sampler uses future randomness.

### Recycling across requests

The [reference and optimized loops](../bench/proofs/ProofStudy/Reservoir.lean) return a history of replies including rejections, plus the remaining range size. The caller can stop, change the next bound or replenish the range. The reference draws a fresh uniform integer for each request. The optimized loop retains a private integer and appends an independent digit in a caller-chosen radix. Radix one adds no randomness.

For instance, start with 14 tickets and ask for four choices. Twelve tickets succeed, leaving three possible residuals per choice. Two tickets reject. The example asks for three choices after success, with no refill. After rejection it appends a random byte to the two remaining possibilities and asks for five choices from a range of 512.

**Both proofs establish a joint law.** At exit, the optimized state has the reference history and size distribution followed by a uniform private draw in that size. The private integer is uniform conditional on the entire public history. Projecting it away gives the same visible transcript for positive initial size. A finite request budget guarantees termination with probability one. For an unrestricted policy the equality compares exit subdistributions, allowing divergence.

**Checking individual replies misses a bug.** Take a uniform integer below four and request two bits. Copying the first bit into the reservoir gives each reply the correct marginal. Correct recycling produces the ordered pair `(0, 1)` with positive probability. Copying makes it impossible. Lean proves both marginal equalities and separates the joint laws.

The [integration test](../bench/proofs/ProofStudy.lean) uses `Refines.reconstructOn` to turn the relational loop proof into a refinement for any request policy. Each index records the history and a positive reservoir size. The loop invariant proves that every reachable exit still has positive size, so the proof never needs a uniform ticket in an empty range. This check is outside the timings below.

### What the two proofs cost

Direct Lean uses the existing semantic theorem `bind_loopSem_reconstruction`. The pRelOL proof sequences two `lifted_act` derivations and uses a new rule derived from `while_closed`, then applies soundness. The [audit](../bench/proofs/CheckProofs.lean) requires both proofs to establish the same goal using the same guard, growth and splitting lemmas. It excludes pRelOL derivations from the direct route and the semantic loop theorem and completeness from the relational route.

| Measured declarations | Theorem lines | Proof nodes | Median kernel ms |
|---|---:|---:|---:|
| Direct loop proof | 8 | 303 | 0.447 |
| pRelOL loop proof and interpretation | 5 | 273 | 0.708 |
| New reusable pRelOL loop rule | 24 | 934 | 0.785 |
| pRelOL including the new rule | 29 | 1,207 | 1.494 |
| Shared support, guard and two steps | 32 | 1,917 | 1.663 |
| Shared progress, visible transcript and termination | 47 | 2,030 | 1.677 |
| Shared counterexample | 12 | 461 | 1.488 |

These are incremental costs given the existing library. Reusing the new rule saves three local lines. Both methods still need the same conditional uniformity argument. This evidence supports letting the author choose the proof method. We replaced redundant ticket derivations in [recovery](../Kuno/Samplers/Recovery.lean) and [shuffle](../Kuno/Samplers/Shuffle.lean) with `reindex`. The rank exchange, paired draws and retry loop retain their relational proofs.

The stateful comparison uses mathematical integers and probabilistic commands. It does not cover machine overflow, compilation of this loop or sampler speed. The four earlier comparisons retain their machine contracts.

## Reproduction

```sh
python3 bench/proofs/run.py --reservoir --check
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
python3 bench/proofs/run.py --reservoir --output .lake/build/reservoir-proofs
```

The archive uses the sources at `4c184e4`. The reorganized checkout has a different fingerprint. The [recorded run](../bench/results/reservoir-proofs/run.json) uses Lean 4.37.0 on Darwin arm64. After one warmup, 39 rounds rotate over 13 declarations. The [summary](../bench/results/reservoir-proofs/summary.csv) reports medians and quartiles of per-round sums. The [counting method](evaluation/proof-study.md#reproduction) excludes imports, elaboration, tactic search and previously checked dependencies. These measurements do not estimate author effort or agent tokens.
