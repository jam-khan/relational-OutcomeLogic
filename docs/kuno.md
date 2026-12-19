# Kuno Phase 3 — Which sampler optimizations are safe?

Kuno uses pRelOL to describe random inputs and output laws. Kraken describes the effects of individual x86-64 instructions. [Three theorems](../Kuno.lean) connect them through the values returned in RAX and RDX. The code is [hand-written System V assembly](../Kuno/X64/Program.lean). This study precedes the design of a source language and compiler.

The [Phase 4.1 language proposal](kuno-language.md) uses these results to design the source syntax, input policies and contracts for resumable samplers.

**The client’s buffer policy changes the answer.** Fusing two bounded draws preserves their joint law under unlimited independent refill and strictly reduces the expected number of words. A caller that can observe exhaustion can distinguish them. For two draws from three choices with four-bit words, fusion increases exhaustion for **every** capacity of at least two words.

## Reproduce the checks

Use the repository root. Lean and Mathlib are pinned to 4.37.0. [Kraken](https://github.com/AeneasVerif/kraken/tree/afdb3e72e82fbf1dc66fe94c8f14125519a0d5ef) is pinned in the same Lake manifest. The pRelOL library stays independent of the application. Import `Kuno` for the combined results.

```sh
lake exe cache get
./scripts/check.sh
clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-x64.S -o .lake/build/kuno-x64.o
```

The check script builds both libraries and audits their axioms. [KunoGate](../scripts/KunoGate.lean) reparses the printed instructions, runs 154 tape calls and 2,316 reservoir calls under Kraken’s executable model, checks the register results, stack and memory, then emits the listing. The last command separately tests the assembler. For a shorter cycle use `lake build Kuno` followed by `lake env lean --run scripts/KunoGate.lean`.

## Read the proofs

| Entry point | Machine proof | Probability result |
|---|---|---|
| `kuno_mul` | [mul_correct](../Kuno/X64/Mul.lean) follows the guard, load, multiply, retry and both exits | [mul_distribution](../Kuno.lean) gives each output and exhaustion probability for every buffer length |
| `kuno_batch` | [batch_correct](../Kuno/X64/Batch.lean) proves both multiplies, rejection, two-lane packing and the cursor | [batch_distribution](../Kuno.lean) recovers the rank. [batch_contract](../Kuno/Batch.lean) compares with independent draws under refill |
| `kuno_recycle` | [recycle_correct](../Kuno/X64/Recycle.lean) discharges both divide-error checks and returns the correct remainder or tail offset | [recycle_distribution](../Kuno.lean) shows that the decoded registers preserve uniformity conditional on the updated public history |

The [shared ABI proof](../Kuno/X64/Basic.lean) returns to the supplied address, restores the stack and callee-saved registers, leaves the direction flag clear and preserves all data memory. The postcondition fixes both result registers. The other caller-saved registers and arithmetic flags are irrelevant to the client.

### Caller obligations

* Supply a well-formed Kraken layout, a valid SysV call frame and the return cell. For the tape routines, RDI points to a readable, non-wrapping little-endian array of RSI words. Empty input requires no word load. The caller supplies a frame for each readable word.
* For `mul`, RDX holds a positive 64-bit bound and RCX holds the threshold. For `batch`, RDX and RCX hold positive bounds below 2³². R8 holds the threshold for their product. [threshold_eq](../Kuno/X64/Mul.lean) justifies computing the threshold as `(-n) % n` in unsigned 64-bit arithmetic.
* For `recycle`, RDI holds a value `u`, RSI its size `m`, RDX the requested bound `n`. Require `u < m` and `n > 0`. A small reservoir with `m < n` always takes the tail branch.
* RAX equal to the all-ones word denotes exhaustion for the readers and rejection for the reservoir. RDX is the total word count for a reader and the residual value for the reservoir. The caller knows the new size from the branch. A successful batch stores the first draw in the low lane and the second in the high lane.

The theorems quantify over valid inputs. They do not prove that an arbitrary C caller supplies this frame, computes the threshold correctly or generates independent words. The AT&T printer, assembler, linker and hardware are outside the machine theorem. The concrete executor uses a test layout and a finite step budget. The proofs quantify over all well-formed layouts and have no testing budget.

## Why the optimization changes the tail

For radix `M` and bound `n`, multiply a uniform word by `n`. Reject when the low half is below `M % n`. Return the high half otherwise. [fiber_card](../Kuno/Multiply.lean) counts exactly `⌊M/n⌋` accepted words for each result. Write `q(n) = (M % n)/M` for the rejection probability.

* [scan_append](../Kuno/Tape.lean) proves that resuming an exhausted scan on another chunk agrees with scanning their concatenation. A successful scan leaves later chunks untouched.
* [tape_retry](../Kuno/Finite.lean) equates exhaustion on a list of `k` independent uniform words with the missing mass of [pRelOL’s retry loop](../RelationalOutcomeLogic/Prob/Retry.lean). It is `q(n)^k`. Each in-range result has the same mass, including when the tape is empty.
* [retry_exact](../Kuno/Multiply.lean) obtains a normalized uniform draw and exactly `1/(1−q(n))` expected words under unlimited fresh refill. This is a separate model of the refill policy. A single finite machine call can exhaust.
* [batch_trial](../Kuno/Tape.lean) proves that multiplying by `a` and multiplying the low half by `b` implements a product-bound trial on the **same word**. Quotient and remainder by `b` recover the two draws. The product-bound law transfers to the independent pair by pRelOL’s bijection rule. For `a*b ≤ M`, fusion costs less than two words in expectation. Separate draws cost at least two.

For separate draws sharing a buffer, [spill_succ](../Kuno/Batch.lean) proves the recurrence directly on independent lists. Start with `S(0) = 1`. Then `S(k+1) = q(a) S(k) + (1−q(a)) q(b)^k`. A miss leaves two draws outstanding. A hit leaves only the second. The batched failure probability is `q(a*b)^k`.

| Four-bit words, a = b = 3 | Expected words with refill | Failure on two words | Failure on k words |
|---|---:|---:|---:|
| Separate | 32/15 | 31/256 | (1 + 15k)/16ᵏ |
| Batched | 16/9 | 49/256 | (7/16)ᵏ |

[Four-bit proof and 64-bit witness](../Kuno/Batch.lean) include `four_bit_worse` and `boundary`. At 64 bits, take `a = 2³¹ + 1` and `b = 2³² − 1`. On the tape `[2, 2]`, separate calls return `(0, 0)` and the batch exhausts. The thresholds are 4, 1 and 9,223,372,034,707,292,161 respectively. Substitution gives two-word exhaustion probabilities of about 2.71 × 10⁻¹⁹ and 0.25. A lower expected word count alone is insufficient for a fixed-buffer rewrite.

## Why a residual needs a size

For a uniform private value `u < m`, split the first `m − m % n` states into equal blocks. On success reveal `u % n` and keep `u / n` in a range of size `m / n`. On rejection subtract the cut and keep the offset in a range of size `m % n`. [inverse_step](../Kuno/Recycle.lean) gives exactly one original value for every supported tag and offset. A zero-width branch has no inputs.

[UniformState](../Kuno/Recycle.lean) says that, for each fixed public history, every private value in the indicated range has the same point weight and every value outside it has weight zero. This formulation works on unreachable histories. `conditional` turns a positive finite row into a uniform conditional probability.

* `step` extends the history with a sample or rejection. The bound can depend on previous decisions.
* `refill` appends an independent digit in radix `B` by computing `B*u + digit` and changes the size to `m*B`. This is natural-number arithmetic. A word implementation must establish representability or retain the wider intermediate.
* `forget` merges histories when the retained information still determines the width. Arbitrary mixtures of different ranges need their own justification.
* `joint_mass` computes the joint law of two successive decisions with no fresh draw. With 14 states and bound 4, every success tag leaves three states and rejection leaves two. Choosing the next bound as three or two respectively gives each of the 14 valid ordered pairs mass 1/14.

A separate four-ticket regression in [KunoGate](../scripts/KunoGate.lean) shows the error in using the original threshold test again. Tickets 0 and 1 return A. On tickets 2 and 3, testing `u < 2` again always returns C. Testing `u − 2 < 1` returns B and C once each.

## Decisions for the next phase

Use **x86-64 System V** for the first lowering proofs. Keep ARM64 for native timing on the current Mac. Treat source execution as deterministic given a tape, explicit private state and owned memory. Compiler correctness preserves returned values, cursor, exhaustion, private state and writes on the same tape. An algorithm rewrite requires a separate statement of what the client can see.

| Client | Required observation |
|---|---|
| Replay or debugging | Per-tape return values, state and cursor. Equal distributions can still give different replay logs. |
| Fixed buffer | Joint law of outputs, exhaustion, public cursor and mutations, including partially written arrays. |
| Hidden fresh refill | Joint law of the whole visible history. Keep a conditional invariant for private randomness. Track word count and latency separately. |

The ten hand translations motivate the following requirements. Only the first three rows have general Kraken proofs here. The other rows record design constraints from the earlier prototypes.

| Routine | On exhaustion or reuse | Arithmetic and memory obligation |
|---|---|---|
| Multiply-high | Resume at the next unread word | Unsigned high and low halves, caller threshold, readable buffer |
| Batched draw | Retry the full pair. Separate draws may have saved the first output | Product bound, two wide multiplies, two packed lanes |
| Reservoir split | Preserve both offset and branch-specific size | Nonzero divisor, no quotient overflow, wide refill |
| Modulo rejection | Consume every rejected word | Threshold and remainder must use the same positive bound |
| Geometric | Carry past complete zero words | Count trailing zeros only on nonzero input. Bound the total bit count |
| Linear weighted choice | Take a ticket below the sum. Keep the offset in its selected bucket | Skip zero weights, guard the sum and preserve stable labels |
| Binary CDF search | Reuse the same ticket and return the same offset | Monotone prefix sums, strict upper bound, safe indices |
| Alias lookup | A selected column can reveal extra information | Power-of-two table, cutoff representation and index bounds |
| Fast Dice Roller | Retain a rejected interval within a call. A resumable version also needs the bit position and interval | Doubling needs headroom. The one-word prototype restricts the bound to 2⁶³ |
| Fisher–Yates | Preserve swaps already performed and resume the unfinished prefix | Disjoint readable tape and writable array, valid swap indices |

Keep the instruction-specific choices in the backend. The source needs wide arithmetic, checked indexing, explicit retry state, bit or word consumption and ownership of mutable buffers. A compiler, an automatic optimizer and an end-to-end native performance claim are outside these results. The next test is to express these ten algorithms and compare their tape traces against the independent hand translations.
