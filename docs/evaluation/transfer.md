# Do the compiler optimizations transfer to other samplers?

We froze the Kuno 9.14 compiler and added [ten sampling algorithms](../../Kuno/Samplers/Programs.lean) with [independent C implementations](../../bench/performance/transfer.c). These workloads are separate from the [original eleven entries](schedules.md#results).

**The broader compiler optimizations transferred to all ten entries.** The selected code ran 2.086× as fast as the baseline Kuno compiler on the geometric mean. The incremental gain over the 9.13 passes was 1.035×, concentrated in bootstrap resampling. Kuno took **1.896× Clang's time**. Reservoir sampling was the one win against Clang. The [compiler backlog](../compiler-backlog.md) prioritizes experiments based on these results.

## Timing results

These are Apple M4 measurements of Kuno's experimental ARM64 translation against native ARM64 C compiled with `clang -O3`. Both consume the same prefilled tape through the same ABI. The [driver](../../bench/performance/transfer_work.h) resets input arguments before every call. A time ratio below one favors Kuno. The middle two columns show speedups, where larger is better.

| Sampler | Timed inputs | Baseline / Kuno | 9.13 / Kuno | Kuno / Clang | Kuno / Clang, fresh tapes |
|---|---|---:|---:|---:|---:|
| Von Neumann debiasing | Flip probability 1/2 or 1/8 | 1.329× | 1.000× | 1.434× | 1.387× |
| Quarter-disk rejection | Two 31-bit coordinates per word | 1.750× | 1.000× | 1.302× | 1.297× |
| Gambler's ruin | Boundaries 8 or 32, horizons 64 or 256 | 1.524× | 1.000× | 4.295× | 3.951× |
| Dropout index compaction | 1,024 indices, retain 1/2 or 7/8 | 1.731× | 1.000× | 1.425× | 1.417× |
| Stochastic rounding | 32 or 4,096 unsigned Q32.32 values | 1.685× | 1.000× | 19.230× | 18.156× |
| Reservoir sampling | Keep 16 of 64 or 32 of 4,096 positions | 1.934× | 1.000× | **0.852×** | **0.807×** |
| Hypergeometric urn | Draw 32 of 64 or 256 of 4,096 balls | 1.944× | 1.000× | 2.016× | 2.037× |
| Sparse graph walk | 16 steps on 64 nodes or 128 on 8,192 | 2.663× | 1.024× | 1.031× | 1.047× |
| Bootstrap sum | 31 or 1,023 draws with replacement | 3.248× | **1.363×** | 1.502× | 1.570× |
| Systematic particle resampling | 32 or 2,048 ancestors from one offset | 4.638× | 1.013× | 1.025× | 1.018× |
| **Geometric mean** | **19 workloads** | **2.086×** | **1.035×** | **1.896×** | **1.863×** |

The [schedule generator](../../bench/performance/schedules.py) uses the same policy for each entry. It tries zero, two, four or six scalar registers, optional buffer caching and both exit contracts. Each recipe has a 9.13 version with `ranges` and a 9.14 counterpart with `paired`, `+safe` and `+draw`. These are new inputs to the existing passes. We did not hand-tune entries after measuring them.

The [search](../../bench/results/transfer-m4/run.json) checked 232 recipes plus 122 fixed plans. After screening duplicates, the 9.13 pool had 221 candidates. The expanded pool retained those and added 62. Both searches trained on the same first 32 rounds. Each chose the smallest code within 2% of its top training score. The [comparison](../../bench/results/transfer-m4/comparison.json) uses paired median time ratios from [32 held-out rounds](../../bench/results/transfer-m4/rounds.csv.gz), then geometric means across workloads within each entry and across entries. The baseline uses `Plan.baseline`. The expanded pool includes schedules that can overwrite private scalar cells. Restricting both searches to the full-frame contract gives 1.032× over 9.13.

## What transferred

- **Bootstrap benefits from draw fusion.** The bound and threshold stay fixed throughout the loop. Each retry can branch back to a single multiply site and compare the low product directly in RAX. At a fixed four-register budget the gain was 1.313×. Enabling only `+draw` reproduced the 9.14 code for that budget. It shrank from 386 to 318 bytes, while the [successful x86-64 probe](../../bench/results/transfer-x64/probe-plans.csv) still executed 359 instructions in both versions. The selected schedules retained a 1.309× gain on 64 [fresh rounds](../../bench/results/transfer-m4/confirmation.csv.gz). Excluding bootstrap, the other nine entries together measured 1.001× on these fresh inputs.
- **Reservoir sampling already benefited from earlier passes.** The same 9.13 schedule won both searches. The [x86-64 probe](../../bench/results/transfer-x64/probes.csv) executed 364 Kuno instructions and 456 Clang instructions while sampling four positions from twenty.
- **Seven entries kept their 9.13 choice.** Stochastic rounding dominates the gap to Clang, although even without it the other nine take 1.465× Clang's time on the held-out rounds. The median of all ten entry ratios is 1.430×.
- **Vectorization explains part of the rounding gap.** Clang processes eight elements per main loop iteration on the M4. With both loop and SLP vectorization disabled for the diagnostic C build, Kuno still took 10.291× as long on fresh tapes. Scalar Clang uses a conditional increment. Kuno branches on each random comparison and repeats the tape and output checks. The experiment does not isolate a cost for each instruction.

## Correctness and measurement boundaries

The compiler theorem applies to each checked Kuno entry under Kraken semantics. It preserves the exit, consumed prefix and buffer effects on each tape. For example, an exhausted rounding call must leave the first write visible and identify the first unfinished row.

```lean
import Kuno.Samplers.Programs
open Kuno.Lang Kuno.Lang.Programs.Transfer

#guard rounding.run 64 [] [0] #[#[0x180000000, 0x200000000], #[0, 0]] ==
  some ⟨.need "More" [1], #[#[0x180000000, 0x200000000], #[2, 0]], 1⟩
```

The timing driver checks output checksums and consumed words every round. The [native replay](../../bench/performance/run.py) compares status, cursor, fields, tape and all final arrays on Lean vectors. [Independent integer oracles](../../bench/performance/transfer_stress.py) checked another 75,008 calls across all candidates and the C references. Input preparation and random word generation are outside the timed region.

The [offline x86-64 comparison](../../bench/results/transfer-x64/comparison.html) covers one fixed probe per entry. Unicorn also checked [3,186 vector calls](../../bench/results/transfer-x64/vector-plans.csv.gz) and [283 probes](../../bench/results/transfer-x64/probe-plans.csv) across the entire pool. The [CPU models](../../bench/results/transfer-x64/models.csv) are estimates. Native x86-64 timing remains unmeasured. The ARM64 translation and C references are tested separately. The new entries have no individual mechanized proofs of their sampling distributions.

## Reproduce

Read the saved results with `python3 bench/performance/report.py bench/results/transfer-m4` and `python3 bench/performance/confirm_transfer.py bench/results/transfer-m4 --report`. Add `--ablation-entry bootstrap` to the first command for fixed-register comparisons. To repeat the experiment, run the following from the repository root.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --transfer
out=.lake/build/transfer
mkdir -p "$out"
python3 bench/performance/schedules.py --transfer > "$out/schedules.json"
python3 bench/performance/optimize.py --transfer --control phase913 --scratch --seed 421700 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/performance/report.py "$out"
python3 bench/performance/confirm_transfer.py "$out" --rounds 64 --seed 631000
python3 bench/performance/transfer_stress.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/trace_plans.py "$out" --transfer --all-inputs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/assembly.py --transfer --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

Supply a path to `--mca` if LLVM-MCA is outside the shell search path. The [assembly guide](assembly.md#reproduce) describes the tool requirements.
