# A researcher's guide to Kuno

Start with one question. **If a faster sampler changes the output on a fixed seed, what entitles a caller to use it?** Kuno splits the answer into an equality of observed probability laws and a per-tape implementation proof. You can inspect both in [one file](../Kuno/Samplers/Packing.lean).

Keep a record of five things for each example you review. Write down what the caller observes, what randomness it supplies, what the transformation changes, the last operation covered by a theorem and the work that changes in the benchmark. If two columns describe different parts of the implementation, you have located a gap worth studying.

## First session · Follow a pair of samples to assembly

### 1. Fix the specification

Return an ordered pair of independent uniform 32-bit integers. Every pair must have probability $2^{-64}$. The caller supplies at least two independent uniform 64-bit words and observes the exit tag, payload and public buffers. It hides the cursor. There are no data buffers in this example.

In [Packing](../Kuno/Samplers/Packing.lean), read `shape`, `original` and `packed`. Both have two scalar slots, a `Pair` exit with two fields and a `Restart` request with no fields. The first program reads twice and masks off both high halves. The replacement reads once, masks the low half and shifts right to get the high half. The `checked` fields discharge the language checks. Uniformity is still a separate obligation.

### 2. Try to break the replacement

Run this block in a scratch Lean file after building the library. The number 8,589,934,593 is $2·2^{32}+1$. The evaluator gets a fuel bound of 32 steps.

```lean
import Kuno.Samplers.Packing
open Kuno.Schedule.Pack

#guard original.run 32 [] [8589934593, 3] == some ⟨.done "Pair" [1, 3], #[], 2⟩
#guard packed.run 32 [] [8589934593, 3] == some ⟨.done "Pair" [1, 2], #[], 1⟩
#guard original.run 32 [] [8589934593] == some ⟨.need "Restart" [], #[], 1⟩
#guard packed.run 32 [] [12884901889, 2] == some ⟨.done "Pair" [1, 3], #[], 1⟩

example : Kuno.Logic.Improves contract original.body packed.body 1 := improves
#check compiled_saving
```

The first two lines disprove equality on this tape. The third exposes a visible restart for a short buffer. The fourth recovers the original answer by changing the input. The key question is whether this last change preserves the probability of **every** input.

### 3. Find the bijection

Let $B=2^{32}$. Write the first two words, low half first, as $(a+Bb,c+Bd)$. The original returns $(a,c)$. The map `transpose` sends them to $(a+Bc,b+Bd)$, so the replacement also returns $(a,c)$. Leave the rest of the tape untouched. Applying the map twice gives the starting tape. Independent uniform inputs give every tape of the same length equal mass, so this permutation preserves the joint law.

In the example above the halves are $(1,2,3,0)$. The new first word is $1+3B$ and the second is 2. Keeping the unused coordinates in the proof makes the transformation invertible. The compiled replacement can discard them.

Follow these declarations in order.

| Declaration | Question it answers |
|---|---|
| `packed_exec` | How does each concrete tape determine the output `out xs`, including the empty tape? |
| `derivation` | How do `inputs_pair` for a finite buffer and `Align.fuse` for fresh reads use the same bijection? Why is replay inadmissible? |
| `proof`, `equivalent` | How does `Proves.sound` yield equality after applying `Result.closed`, which drops only the cursor? |
| `finite_closed_iff`, `full_ne`, `replay_ne` | What fails at capacity one, with a public cursor or with chosen inputs? At capacity zero both request a restart. |
| `word_saving`, `improves` | Why do both legal calls terminate with mass one and have expected cursor values two and one? |

The exact benefit here is **one random word per permitted call**. It gives no timing prediction. A subsequent user of the same generator could observe its changed state. That caller needs an argument about the sequence of requests.

### 4. Read the theorem at the compiler boundary

`compiled_saving` takes a checked `Artifact packed`, capacity `k` and proof `2 ≤ k`. Let `answers` be the distribution of `out xs` for an iid tape of length `k`. Its three conclusions have different quantifiers.

1. The original finite law and `answers` agree after the public projection.
2. Adding one to the expected cursor of `answers` costs at most the original expected cursor.
3. **For every tape** `xs` the scheduled entry implements `out xs`. This includes short tapes, even though the distributional replacement requires sufficient supply.

Read [`Artifact.compiledImprovement`](../Kuno/Schedule.lean), then [`Implements` and `compileWith_decode`](../Kuno/Compiler.lean). For a well-formed layout and a valid initial machine state, Kraken reaches the return address and decoding produces the promised result. The general compiler theorem takes a terminating source execution. Here `packed_exec` provides one for every tape.

### 5. Inspect the actual output

[`checkPack`](../tests/CompilerTests.lean) calls `Pack.select 2 false [.pin 0, .pin 1]`. This checks capacity and the hidden cursor before scheduling. The script requests register placement. It cannot authorize the change in word consumption. The gate uses the chosen plan and entry with `compileWith`, executes test cases in Kraken and prints the assembly.

```sh
lake build CompilerTests
lake env lean --run tests/CompilerGate.lean
sed -n '/^kuno_gen_one_word:/,$p' .lake/build/kuno-pack-x64.S
head -n 2 .lake/build/kuno-pack.jsonl
```

Compare the two bodies in the assembly file. Each tape load uses `(%rsi,%r9,8)`. There are two in `two_words` and one in `one_word`. Here is the successful path after the bounds check in `one_word`.

```asm
movq (%rsi,%r9,8), %rax
incq %r9
movq %rax, (%rdi)
movq %rax, %r11
movq %r11, %rax
movq $4294967295, %rcx
andq %rcx, %rax
movq %rax, 16(%rdi)
movq %r11, %rax
shrq $32, %rax
movq %rax, 32(%rdi)
movq $5, %rax
movq %r9, %rdx
ret
```

`RDI` points to the frame and `RSI` to the tape. The prologue saves the input length from `RDX` in `R8` and initializes the cursor `R9` to zero. The mask and shift write the two fields at byte offsets 16 and 32. `RAX` returns tag 5 for `Pair` and `RDX` returns the cursor. Follow the other branch to see tag 6 for `Restart`. These codes depend on this entry's signature.

The [ABI and trust assumptions](compiler.md#preconditions-and-trust) matter. The proof concerns Kraken instructions. The printer, assembler, linker, hardware and actual random source need separate evidence. The experimental ARM64 translation used for timing also lies outside that theorem.

## Week 1 · From probability to programs

| Day | Read | Check your understanding |
|---|---|---|
| 1 | Work through the example above and [contracts](contracts.md). | Write down the weakest finite capacity condition for equality and the stronger one for saving a word. |
| 2 | [Weights](../Kuno/Core/Weights.lean), [probability](../Kuno/Core/Probability.lean) and [relations](../Kuno/Core/Relations.lean). | Expand the mass of a projected pair. Where does the factor for each discarded coordinate cancel? |
| 3 | [Language](language.md), [syntax](../Kuno/Lang/Syntax.lean) and [execution](../Kuno/Lang/Execution.lean). | Trace a read past the tape, an invalid buffer access and an evaluator run with too little fuel. |
| 4 | [Distributions](../Kuno/Lang/Distributions.lean) and [retry](../Kuno/Core/Retry.lean). | Read `finite_completed` and `fresh_eq_iSup`. Identify the results included in the limit and the assumptions needed for termination. |
| 5 | [Composition](../Kuno/Rewrite.lean), [calculus](../Kuno/Core/Calculus.lean), [rules](logic.md) and [completeness](../Kuno/Completeness.lean). | Prove a tiny ticket identity in two ways. Identify the common counting lemma and the part specific to each proof style. |

**Three distinctions to keep clear**

- `RelOL.Prob.Weight α` assigns extended nonnegative real mass to each outcome. Normalization needs a proof. A subprobability can have total mass below one. Projecting an exit does not renormalize away missing mass.
- A request for more words and an execution fault are observable exits. A diverging execution contributes no exit. An evaluator returning `none` under a particular fuel bound does not establish divergence. Use `Exec` for the machine proof.
- Replay fixes a tape. A finite supply randomizes the entire tape of a given length. A fresh supply draws at each read. To implement the latter with finite chunks, account for restart or resume, retained state and progress. A proof about independent calls cannot justify sharing a hidden residual between them.

**How much logic is essential?** [`Proves.sound`](../Kuno/Logic.lean) turns a derivation into a public equivalence. `Proves.complete` goes the other way using unrestricted mathematical assertions. `proves_iff_transcript` characterizes all permitted bounded adaptive clients. Completeness does not construct an efficient coupling or discover an invariant. A direct mass calculation often handles a finite table. In [recycling](proofs.md) the difficult fact is uniformity conditional on the entire visible history. Try copying the first fair bit as the second. Both marginals pass, yet the pair `(0,1)` disappears.

## Week 2 · From a rewrite to a checked call

| Day | Read | Check your understanding |
|---|---|---|
| 6 | [Integer draws](samplers/bounded.md) and [paired shuffle](samplers/shuffle.md). | Separate the law change from replacing division with multiplication. Check bounds, rejection, checkpoints and the terminal permutation. |
| 7 | [Scheduling](scheduling.md), [artifacts and call chains](../Kuno/Schedule.lean) and [liveness](../Kuno/Schedule/Liveness.lean). | Change the packing selection to capacity one, then expose the cursor. Explain each refusal. Locate the proof that workspace still fits after an edit. |
| 8 | [Compiler map](compiler.md#what-the-proof-covers), [emission](../Kuno/Compiler/Emit.lean) and [simulation](../Kuno/Compiler.lean). | Follow one conditional from emitted labels through `simulate` and `Final.decode`. List the required memory separation and layout hypotheses. |
| 9 | [Subset selection](samplers/subsets.md), [selection measurements](evaluation/selection.md) and [the selector](../Kuno/Samplers/Selection.lean). | Explain why different orderings represent the same set. Give a caller for which exposing that order invalidates the rewrite. Compare schedules under a fixed memory budget. |
| 10 | [Evidence audit](evaluation/audit.md) and [regression suite](evaluation/README.md). | Trace a reported speedup to the two pieces of code actually timed. Identify the theorem about the faster piece, then list every operation it leaves to the host. |

For a two-week review, finish by choosing one example to strengthen. The [theorem index](theorems.md) locates the public results. [DerivationGate](../tests/DerivationGate.lean) checks selected proof dependencies, while [AxiomGate](../tests/AxiomGate.lean) checks the axiom boundary. Neither can decide whether a theorem states the contract an application needs.

## Optional week 3 · Challenge the application claims

| Day | Case | Question to answer before expanding the framework |
|---|---|---|
| 11 | [DuckDB](evaluation/database.md) | Is the dense ID mapping valid for the snapshot? What happens to the bag law when equal rows occur? Charge the guard once and amortize it. |
| 12 | [PyTorch Geometric](evaluation/graph.md) | Which legal set is unreachable in the four-vertex example? Keep the complement index fixed and identify the cost of membership checks. |
| 13 | [DistributedSampler](evaluation/distributed.md) | Show how two uniform rank marginals can violate joint coverage. Locate the unproved publication step between processes. |
| 14 | [Weighted choice and recovery](samplers/weighted-recovery.md), [llama.cpp](evaluation/llama.md) and [CUDA multinomial](evaluation/multinomial.md). | Distinguish exact ticket mass, rounding before the draw and loss of support. Determine which code performs pruning and which code is generated. |
| 15 | [Proof comparison](evaluation/proof-study.md) and [roadmap](roadmap.md). | Pick 3–5 candidates. For each, name the weakest missing theorem or missing control experiment that could change your decision. |

A useful review outcome is a short list of concrete claims you would defend, with a theorem, a failing input for an unsafe alternative, and a matched measurement for each. Keep claims about distribution, resource use and application speed distinct.
