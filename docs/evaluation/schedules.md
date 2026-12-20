# Schedule evaluation

The [scheduling guide](../scheduling.md) explains how to propose, check and replay a transformation. All timings below use prefilled tapes and the experimental M4 translation. The instruction counts and code sizes describe the x86-64 programs.

## Archived comparisons

Each archive stores the original experiment. Keep the selection and its selected schedules together when replaying it. Use `python3 bench/performance/report.py bench/results/phase914-m4` to inspect the most recent comparison. Earlier measurements use their original source revisions.

| Experiment | Archived M4 run |
|---|---|
| Fixed plans | [compiler-m4](../../bench/results/compiler-m4/run.json) |
| Source edits | [schedules-m4](../../bench/results/schedules-m4/run.json) |
| Adaptive policies | [phase97-m4](../../bench/results/phase97-m4/run.json) |
| Write-back and buffer registers | [phase98-m4](../../bench/results/phase98-m4/run.json) |
| Operand lowering | [phase910a-m4](../../bench/results/phase910a-m4/run.json) |
| Register allocation and scratch exits | [phase910bc-m4](../../bench/results/phase910bc-m4/run.json) |
| Loop transformations | [phase911-m4](../../bench/results/phase911-m4/run.json) |
| Instruction selection | [phase912-m4](../../bench/results/phase912-m4/run.json) |
| Liveness and scheduling | [phase913-m4](../../bench/results/phase913-m4/run.json) |
| Sampler-specific lowering | [phase914-m4](../../bench/results/phase914-m4/run.json) |

## SIMD

A separate [Kraken loop](../../Kuno/Samplers/Packing.lean) splits two packed words into four zero-extended 32-bit samples using AVX unpack instructions. `packedFields` proves the lane values match the packed sampler. The pointer loop itself has 12 Kraken execution tests, including zero blocks and unaligned addresses. It is outside `Artifact.correct` and the 11-entry search.

The [probe](../../bench/performance/vector.c) compares against scalar and optimized C. On the [M4 NEON proxy](../../bench/results/phase97-m4/vector.csv), the median speedup over optimized C was 1.19× for 1,024 blocks and 1.00× for 32,768 blocks. The native workflow links the Kraken object on AVX-capable x86-64 machines.

## Results

The [M4 run](../../bench/results/phase914-m4/run.json) kept all 596 earlier candidates byte for byte. Of 788 recipes, 139 were new and 55 added distinct programs, bringing the pool to 651. Each search chose a schedule for each entry on the first 32 rounds. The [comparison](../../bench/results/phase914-m4/comparison.json) uses the other 32 rounds from the same run. Each entry has equal weight in the geometric mean.

| Entry | 9.13 time / 9.14 time | 9.14 time / Clang time | x86-64 bytes, old → new |
|---|---:|---:|---:|
| `gcc_bound` | 0.996× | 0.912× | 222 → 186 |
| `cached_bound` | 1.032× | 1.085× | 151 → 127 |
| `gcc_pair` | 1.013× | 1.039× | 328 → 272 |
| `mul_pair` | 1.002× | 1.004× | 350 → 317 |
| `gcc_shuffle` | 1.454× | 1.190× | 808 → 564 |
| `mul_shuffle` | 1.568× | 0.973× | 793 → 597 |
| `weighted` | 1.028× | 1.189× | 239 → 190 |
| `inverse` | 1.133× | 1.003× | 165 → 106 |
| `speculative` | 1.000× | 1.246× | 466 → 466 |
| `spec_cdf` | 1.000× | 1.124× | 385 → 385 |
| `spec_reuse` | 1.000× | 1.118× | 419 → 419 |
| **All 11 entries** | **1.097×** | **1.076×** | **4,326 → 3,629** |

Times compare the experimental ARM64 translation on an M4 with native ARM64 Clang `-O3` on prefilled tapes. The translation is outside the proof. Native x86-64 timing and hardware counters remain unmeasured.

**Where the gain came from.** The [selected schedules](../../bench/results/phase914-m4/selected-schedules.json) measured 3.005× over baseline. Excluding the two shuffles, the gain over 9.13 was 1.022×. Restricting both searches to the full-frame contract gave 1.030× across all entries. The main table also admits schedules that leave private scalar cells unspecified on return.

The fixed-schedule comparison uses the [archived 9.13 allocations](../../bench/results/phase913-m4/selection.json) with private scratch cells. Enabling `paired` on top of `samples` gave **1.263×** on `gcc_shuffle` and **1.548×** on `mul_shuffle`. Each improved at 31, 1,024 and 32,768 rows. Adding `+safe` gave another 1.147× on `gcc_shuffle`. Across all entries, adding `+draw` to those passes gave 1.021× and saved 210 bytes. On `mul_shuffle`, the archived control uses five registers while this run's control chose four. That difference accounts for the two starting instruction counts below.

| 31-row x86-64 probe | 9.13 control | Fixed allocation before → after `samples` → after `paired` | 9.14 selected | Clang |
|---|---:|---:|---:|---:|
| `gcc_shuffle` instructions | 938 | 938 → 938 → 803 | 758 | 697 |
| `mul_shuffle` instructions | 723 | 697 → 652 → 562 | 562 | 668 |

The [probe traces](../../bench/results/phase914-x64/probe-plans.csv) show three bounds checks disappearing per pair on `mul_shuffle`, saving 135 instructions over 15 pairs. The [selected code and Clang](../../bench/results/phase914-x64/comparison.html) both read 15 words and make 120 array accesses. Kuno executes 49 conditional jumps and Clang executes 79. The [LLVM models](../../bench/results/phase914-x64/models.csv) illustrate why instruction counts alone cannot determine speed. With aliasing allowed, the Skylake estimate for Kuno moves from 411 to 396 cycles relative to the archived selection, while Zen 3 moves from 412 to 418.

## Reproduce

Read the [118,528 timings](../../bench/results/phase914-m4/rounds.csv.gz) with `python3 bench/performance/report.py bench/results/phase914-m4`. Append `--ablation-entry mul_shuffle` to isolate one entry. After `./scripts/check.sh`, repeat the run with these commands. The [assembly guide](assembly.md#reproduce) covers LLVM tool selection.

```sh
out=.lake/build/phase914
mkdir -p "$out"
python3 bench/performance/schedules.py --phase914 > "$out/schedules.json"
python3 bench/performance/optimize.py --control phase913 --scratch --seed 141400 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/performance/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/trace_plans.py "$out" --all-inputs --shuffle-resumes
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/assembly.py --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

Unicorn checked [38,548 vector calls](../../bench/results/phase914-x64/vector-plans.csv.gz) and [1,102 probes](../../bench/results/phase914-x64/probe-plans.csv). An additional [short-tail check](../../bench/performance/trace_plans.py) covered 143,000 calls across 200 shuffle schedules, including 32,200 requests for more input. Both saved selections reproduced their x86-64 objects byte for byte.
