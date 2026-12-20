# Bounded draws, pairing and recycling

Three handwritten [Kraken contracts](../../Kuno/X64/Contracts.lean) combine an exact per-tape implementation with a distribution over random tapes. These routines are independent checks of the [compiler](../compiler.md).

## Reproduce the checks

Use the repository root. Lean and Mathlib are pinned to 4.37.0. [Kraken](https://github.com/AeneasVerif/kraken/tree/afdb3e72e82fbf1dc66fe94c8f14125519a0d5ef) is pinned in the same Lake manifest. Import `Kuno` for the combined results.

```sh
lake exe cache get
./scripts/check.sh
clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-x64.S -o .lake/build/kuno-x64.o
```

The check script builds Kuno and audits its axioms. [X64Gate](../../tests/X64Gate.lean) reparses the printed instructions, runs 154 tape calls and 2,316 reservoir calls under Kraken’s executable model, checks the register results, stack and memory, then emits the listing. The last command separately tests the assembler. For a shorter cycle use `lake build Kuno` followed by `lake env lean --run tests/X64Gate.lean`.

## Read the proofs

| Entry point | Machine proof | Probability result |
|---|---|---|
| `kuno_mul` | [mul_correct](../../Kuno/X64/Kernels.lean) follows the guard, load, multiply, retry and both exits | [mul_distribution](../../Kuno/X64/Contracts.lean) gives each output and exhaustion probability for every buffer length |
| `kuno_batch` | [batch_correct](../../Kuno/X64/Kernels.lean) proves both multiplies, rejection, two-lane packing and the cursor | [batch_distribution](../../Kuno/X64/Contracts.lean) recovers the rank. [batch_contract](../../Kuno/Samplers/Rejection.lean) compares with independent draws under refill |
| `kuno_recycle` | [recycle_correct](../../Kuno/X64/Kernels.lean) discharges both divide-error checks and returns the correct remainder or tail offset | [recycle_distribution](../../Kuno/X64/Contracts.lean) shows that the decoded registers preserve uniformity conditional on the updated public history |

The [shared ABI proof](../../Kuno/X64/Kernels.lean) returns to the supplied address, restores the stack and callee-saved registers, leaves the direction flag clear and preserves all data memory. The postcondition fixes both result registers. The other caller-saved registers and arithmetic flags are irrelevant to the client.

### Caller obligations

* Supply a well-formed Kraken layout, a valid SysV call frame and the return cell. For the tape routines, RDI points to a readable, non-wrapping little-endian array of RSI words. Empty input requires no word load. The caller supplies a frame for each readable word.
* For `mul`, RDX holds a positive 64-bit bound and RCX holds the threshold. For `batch`, RDX and RCX hold positive bounds below 2³². R8 holds the threshold for their product. [threshold_eq](../../Kuno/X64/Kernels.lean) justifies computing the threshold as `(-n) % n` in unsigned 64-bit arithmetic.
* For `recycle`, RDI holds a value `u`, RSI its size `m`, RDX the requested bound `n`. Require `u < m` and `n > 0`. A small reservoir with `m < n` always takes the tail branch.
* RAX equal to the all-ones word denotes exhaustion for the readers and rejection for the reservoir. RDX is the total word count for a reader and the residual value for the reservoir. The caller knows the new size from the branch. A successful batch stores the first draw in the low lane and the second in the high lane.

The theorems quantify over valid inputs. They do not prove that an arbitrary C caller supplies this frame, computes the threshold correctly or generates independent words. The AT&T printer, assembler, linker and hardware are outside the machine theorem. The concrete executor uses a test layout and a finite step budget. The proofs quantify over all well-formed layouts and have no testing budget.

## Why the optimization changes the tail

For radix `M` and bound `n`, multiply a uniform word by `n`. Reject when the low half is below `M % n`. Return the high half otherwise. [fiber_card](../../Kuno/Samplers/Rejection.lean) counts exactly `⌊M/n⌋` accepted words for each result. Write `q(n) = (M % n)/M` for the rejection probability.

* [scan_append](../../Kuno/Samplers/Primitives.lean) proves that resuming an exhausted scan on another chunk agrees with scanning their concatenation. A successful scan leaves later chunks untouched.
* [tape_retry](../../Kuno/Samplers/Rejection.lean) equates exhaustion on a list of `k` independent uniform words with the missing mass of [pRelOL’s retry loop](../../Kuno/Core/Retry.lean). It is `q(n)^k`. Each in-range result has the same mass, including when the tape is empty.
* [retry_exact](../../Kuno/Samplers/Rejection.lean) obtains a normalized uniform draw and exactly `1/(1−q(n))` expected words under unlimited fresh refill. This is a separate model of the refill policy. A single finite machine call can exhaust.
* [batch_trial](../../Kuno/Samplers/Primitives.lean) proves that multiplying by `a` and multiplying the low half by `b` implements a product-bound trial on the **same word**. Quotient and remainder by `b` recover the two draws. The product-bound law transfers to the independent pair by pRelOL’s bijection rule. For `a*b ≤ M`, fusion costs less than two words in expectation. Separate draws cost at least two.

For separate draws sharing a buffer, [spill_succ](../../Kuno/Samplers/Rejection.lean) proves the recurrence directly on independent lists. Start with `S(0) = 1`. Then `S(k+1) = q(a) S(k) + (1−q(a)) q(b)^k`. A miss leaves two draws outstanding. A hit leaves only the second. The batched failure probability is `q(a*b)^k`.

| Four-bit words, a = b = 3 | Expected words with refill | Failure on two words | Failure on k words |
|---|---:|---:|---:|
| Separate | 32/15 | 31/256 | (1 + 15k)/16ᵏ |
| Batched | 16/9 | 49/256 | (7/16)ᵏ |

[Four-bit proof and 64-bit witness](../../Kuno/Samplers/Rejection.lean) include `four_bit_worse` and `boundary`. At 64 bits, take `a = 2³¹ + 1` and `b = 2³² − 1`. On the tape `[2, 2]`, separate calls return `(0, 0)` and the batch exhausts. The thresholds are 4, 1 and 9,223,372,034,707,292,161 respectively. Substitution gives two-word exhaustion probabilities of about 2.71 × 10⁻¹⁹ and 0.25. A lower expected word count alone is insufficient for a fixed-buffer rewrite.

## Why a residual needs a size

For a uniform private value `u < m`, split the first `m − m % n` states into equal blocks. On success reveal `u % n` and keep `u / n` in a range of size `m / n`. On rejection subtract the cut and keep the offset in a range of size `m % n`. [inverse_step](../../Kuno/Samplers/Recycling.lean) gives exactly one original value for every supported tag and offset. A zero-width branch has no inputs.

[UniformState](../../Kuno/Samplers/Recycling.lean) says that, for each fixed public history, every private value in the indicated range has the same point weight and every value outside it has weight zero. This formulation works on unreachable histories. `conditional` turns a positive finite row into a uniform conditional probability.

* `step` extends the history with a sample or rejection. The bound can depend on previous decisions.
* `refill` appends an independent digit in radix `B` by computing `B*u + digit` and changes the size to `m*B`. This is natural-number arithmetic. A word implementation must establish representability or retain the wider intermediate.
* `forget` merges histories when the retained information still determines the width. Arbitrary mixtures of different ranges need their own justification.
* `joint_mass` computes the joint law of two successive decisions with no fresh draw. With 14 states and bound 4, every success tag leaves three states and rejection leaves two. Choosing the next bound as three or two respectively gives each of the 14 valid ordered pairs mass 1/14.

A separate four-ticket regression in [X64Gate](../../tests/X64Gate.lean) shows the error in using the original threshold test again. Tickets 0 and 1 return A. On tickets 2 and 3, testing `u < 2` again always returns C. Testing `u − 2 < 1` returns B and C once each.
