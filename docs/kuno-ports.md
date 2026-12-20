# Kuno Phase 6 — Library samplers

[Five Kuno entries](../Kuno/Lang/Production.lean) compile to x86-64 through the [same compiler](kuno-compiler.md). The first four have executable library references. The fifth has a Lean proof for an exact integer version of a speculative decoding step.

The [upstream benchmarks](kuno-upstream.md) compare optimized Kuno with the released C and Rust samplers in GSL, NumPy, rand and rand_distr.

## A rejection changes the next draw

Suppose the draft always proposes token A and the target assigns weights `[2, 1, 1]` to A, B and C. Draw a uniform decision ticket `u` in `[0, 4)`. Accept A for 0 and 1. On rejection there are only two possible values left.

| Decision ticket | Reuse the high bit `u / 2` | Use the offset `u - 2` on rejection |
|---|---|---|
| 0 | A | A |
| 1 | A | A |
| 2 | C | B |
| 3 | C | C |

The high bit is always 1 after rejection, so B disappears. The offset is uniform on the two recovery tickets in this example. For a general table the rejected interval and the recovery range may have different widths. The reference kernel takes an independent recovery ticket. [CompilerGate](../scripts/CompilerGate.lean) tests both reuse choices on this example.

### What Lean proves

Write `q` for draft counts, `p` for target counts and `T` for their common positive total. The caller supplies three integers. Choose proposal `x` with probability `q[x] / T`, then choose `u` uniformly below `q[x]` and an independent `v` uniformly below `W = max(1, Σᵢ max(p[i] - q[i], 0))`. This gives every valid triple the same probability. The kernel reads no tape words.

Accept `x` when `u < p[x]`. Otherwise select the interval containing `v` in the concatenated positive target surpluses. Equal totals make the number of rejected proposal tickets equal to the total recovery mass. When the tables agree, `v = 0` is unused.

- [`token_count` and `law`](../Kuno/Speculative.lean) count exactly `p[y] × W` triples yielding each token `y` and derive its pRelOL weight.
- [`Kuno.Speculative.compiled_law`](../Kuno/Compiler/Speculative.lean) proves that the generated Kraken call returns that token for each triple. It preserves both tables and returns cursor zero. The token law is `p[y] / T` after hiding the acceptance tag. It assumes aligned 64-bit count tables, length below 2⁶⁴, `W ≤ 2⁶⁴` and the [machine preconditions](kuno-compiler.md).
- [vLLM 0.10.2](https://github.com/vllm-project/vllm/blob/v0.10.2/vllm/v1/sample/rejection_sampler.py#L516-L536) uses a floating-point ratio test and [exponential sampling for recovery](https://github.com/vllm-project/vllm/blob/v0.10.2/vllm/v1/sample/rejection_sampler.py#L600-L622). Kuno models a single token using integer intervals. Floating-point endpoints, the GPU implementation, random number generation and the full decoder are outside this theorem. The [pRelOL decoder case study](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean) treats multiple rounds separately.

[Phase 12](kuno-rewrites.md) proves a compiled alternative with no independent recovery ticket, including cases with several rejecting proposals. Its contract hides the proposal on rejection.

## Frozen inputs and observations

The C names start with `kuno_gen_`. The [build script](../scripts/ports/build.py) pins the archives by SHA-256. The [C++ runner](../scripts/ports/gcc.cpp) instantiates Debian libstdc++ 14.2.0-19 with Clang and an unsigned generator spanning the full 64-bit range. The [Rust runner](../scripts/ports/weighted.rs) uses `rand` 0.9.2 with `rand_core` 0.9.3. Both stop at the first missing word. Kuno adds explicit checkpoints for this finite input interface.

| Entry | Inputs and observable behavior | Cases |
|---|---|---:|
| `gcc_bound` | [`uniform_int_distribution`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/uniform_int_dist.h#L240-L300) on `[0, n-1]` for `n > 0`. Compute the rejection threshold only if the low product is below `n`. Return `Sample` or `Restart`. | 105 |
| `gcc_pair` | [`__gen_two_uniform_ints`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/stl_algo.h#L3674-L3682) with `0 < a × b < 2⁶⁴`. Draw a rank, return quotient and remainder by `b` or `PairStart`. | 75 |
| `gcc_shuffle` | [`std::shuffle`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/stl_algo.h#L3696-L3755) on mutable 64-bit rows. Start at index 1. For lengths below 2³², do one initial swap for even lengths and draw the remaining swaps in pairs. Resume at `Next(i)` with the mutated array. Tested lengths range from 0 to 31. | 70 |
| `weighted` | [`WeightedIndex<u64>`](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/distr/weighted/weighted_index.rs#L358-L368) with positive total `T < 2⁶⁴`, `2⁶⁴ mod T` and cumulative weights excluding the final total. Search for the first prefix strictly greater than the ticket. The caller prepares valid tables. | 75 |
| `speculative` | The integer kernel above. Exhaust all triples on three small tables, then check a large ticket, an invalid proposal ticket and an out-of-range recovery ticket. | 33 |

The library comparisons check outputs, consumption and partial writes. They supply evidence on these inputs. The compiler theorem proves preservation of the specified Kuno computation independently of those tests. The single-draw baseline follows [Lemire, Algorithm 5](https://arxiv.org/abs/1805.10941). The paired comparison also runs Kuno’s [two-product variant](../Kuno/Lang/Pair.lean), based on [batched ranged generation](https://arxiv.org/abs/2408.06213).

## A data-loader client

[`epoch.c`](../clients/epoch.c) calls the [paired multiply shuffle](kuno-shuffle.md) through the [C interface](../clients/epoch.h). Build the generated assembly with `-DKUNO_TUNED` to link both paired entries. `epoch_feed_rank` uses division and can resume the same checkpoint. Each worker initializes its own row IDs with `epoch_init`, feeds identical tape chunks via `epoch_feed` and advances by the returned word count. After completion, `epoch_batch` returns every `workers`-th index starting at the worker’s rank. There is no padding. Before completion it returns zero rows.

The [linked tests](../scripts/check-ports.py) split each shuffle tape at every boundary and run three workers with each paired entry. They check partial arrays, resume positions, total consumption and the complete row sequence of each worker. This is a standalone client, with no dependency on a training framework.

The [optimization study](kuno-tuning.md) retains these entries as baselines, compares six variants and records timing, word use and failure cases.

## Reproduce

```sh
./scripts/check.sh
python3 scripts/ports/build.py --fetch
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 python scripts/check-ports.py
```

The first command runs the Lean gates and writes `.lake/build/kuno-compiled-x64.S`, `kuno-ports.h` and `kuno-compiled.jsonl` under `.lake/build`. With Clang it also compiles the client. The optional second command requires `curl`, `bsdtar`, Clang, Rust and either `ld.lld` or Rust’s bundled `rust-lld`. Omit `--fetch` to reuse cached archives offline.

The last command runs the linked x86-64 image under Unicorn, compares against the C++ and native Rust runners and checks the integer kernel against a separate cumulative-sum implementation. It needs permission to allocate executable memory. Emulation checks behavior only.
