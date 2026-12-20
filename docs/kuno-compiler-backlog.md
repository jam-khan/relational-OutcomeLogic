# Kuno compiler backlog

The [research roadmap](kuno-roadmap.md) follows the [shuffle and data-loader client](kuno-shuffle.md) with sampling without replacement. The numbered compiler experiments below are independent follow-ups to Phase 9.

Phase 9.14 is the baseline for [Phase 10](kuno-observations.md). These are deferred experiments. Every compiler pass below must preserve the decoded result on **each tape**, including the exact cursor, faults, checkpoint fields and partial writes. Changing the number of draws requires a separate sampling proof.

## What to try first

Start with **scalar conditional updates** in [stochastic rounding and gambler’s ruin](../Kuno/Lang/Transfer.lean). Kuno took 19.230× and 4.295× Clang’s time respectively in the [transfer study](kuno-transfer.md). Even with both forms of Clang vectorization disabled, the fresh-tape rounding ratio was 10.291×. These are measurements of the experimental ARM64 translation on an M4. They identify candidates for experiments and give no native x86-64 speedup estimate.

## 9.15 — Branches on random data

| Priority | Candidate | First test and proof obligation |
|---|---|---|
| a | Generalize [`selectCode`](../Kuno/Compiler/Emit.lean) beyond its two-assignment search pattern | Handle a shared destination, a skipped arm and reversed predicates. Evaluate both alternatives only when they are pure and safe. |
| b | Conditional increment and decrement | Round with `base + (ticket < fraction)` and update capital by ±1 in ruin. Preserve unsigned comparisons, 64-bit wraparound and the pre-update value. |
| c | Materialize a predicate as 0 or 1 | Compare conditional moves with flag-based arithmetic supported by Kraken. Check the high bits of the destination and all live flags. |
| d | Update several counters from the same decision | In the urn sampler, decrement remaining red balls and increment hits together. Check dependencies between updates and retain any old values still needed. |
| e | Reuse comparisons | Share a predicate across adjacent updates only until its inputs or flags change. Keep control flow for reads, exits and potentially invalid memory accesses. |
| f | Make each choice independently selectable | Keep the branch as a candidate. Compare balanced and skewed decisions with identical register assignments, then rerun schedule selection. |

## 9.16 — Counted loops and memory

1. **Check tape capacity once** for fixed-rate loops such as rounding and dropout. Run the existing checked path on short tapes so the first unfinished row and all prior writes survive. Rejection loops have no fixed draw count.
2. **Carry bounds between buffers.** Rounding checks that the output is at least as long as the input. Propagate that fact through the loop. For dropout, prove that the number of retained indices never exceeds the number visited.
3. **Reduce address calculations and descriptor loads.** Compare advancing pointers with scaled indices, keep hot lengths and bases in registers, and measure the extra spills. Prove non-wrapping addresses and exact restoration on every exit.
4. **Unroll only guarded blocks.** Compare two and four scalar iterations before vectorizing. Exercise zero length, partial blocks, early exits and every short tape around a block boundary.

## 9.17 — Verified SIMD

- Start with Q32.32 rounding. Preserve the correspondence between each input, its tape word and its output, including unsigned comparisons and the carry out of the integer part. Use a scalar tail and guard every full-width access.
- Prove the loop under Kraken’s memory and register contract before enabling it in schedules. The [existing AVX probe](kuno-schedules.md#fixed-rate-simd-probe) checks lane values and tests the pointer loop. It supplies no compiler theorem for a vectorized loop.
- Try dropout compaction second. Preserve index order, exact output length and the untouched suffix of the buffer. Include alignment, permitted aliasing and short-tape cases in the proof and replay tests.

## 9.18 — Decide what to keep

- Compare each pass with the frozen [original eleven](kuno-schedules.md#phase-914f-results) and [ten transfer entries](kuno-transfer.md). Once a pass is designed around the new ten, use additional unseen programs to assess generalization.
- Hold the ABI, scratch policy, training budget and tapes fixed. Report paired time ratios, code size, dynamic branches, frame accesses, words consumed and search time. Compare against both ordinary `clang -O3` and scalar Clang for vector candidates.
- Replay the selected objects and check boundary cases before timing. Use the [offline x86-64 comparison](kuno-assembly.md) for instruction traces. Reserve native x86-64 timing and hardware counters for the paper evaluation.
