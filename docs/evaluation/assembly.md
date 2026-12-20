# x86-64 assembly comparison

The [upstream comparison](models.md) models shuffle and subset sampling against GSL and Rust. This page records the original experiment. The [9.14 comparison](../../bench/results/phase914-x64/comparison.html) covers the original eleven entries. The [transfer study](transfer.md) includes a separate [assembly report for ten new algorithms](../../bench/results/transfer-x64/comparison.html).

[Open the offline report](../../bench/results/phase975-x64/comparison.html) to select a sampler and input. Each listing shows how many times the emulator executed an instruction and which memory it accessed. Choose **Stores overwritten before read** to inspect the writes a later iteration replaces.

The [Phase 9.7 selection](../../bench/results/phase97-m4/selection.json) came from the M4 timing experiment. Here we reassembled those schedules for x86-64 Linux, then compared them with the [independent C implementations](../../bench/performance/kernels.c) built by Apple Clang 17 at `-O3 -march=x86-64 -ffreestanding -fPIC`. The 11 Kuno functions occupy **4,488 bytes** and contain **1,240 instructions**. Clang totals **3,041 bytes** and **929 instructions**. [Static counts](../../bench/results/phase975-x64/static.csv) use ELF symbol sizes, excluding padding between functions.

## Which instructions run?

Each cell gives **Kuno / Clang** for one checked call. These [fixed inputs](../../bench/performance/x64_paths.py) exercise particular paths. Their frequencies have no workload interpretation.

| Sampler and input | Instructions | Frame accesses | Stack accesses | Array accesses |
|---|---:|---:|---:|---:|
| `gcc_bound` first draw | 26 / 39 | 10 / 2 | 0 / 8 | 0 / 0 |
| `mul_pair` first draw | 42 / 52 | 19 / 4 | 0 / 12 | 0 / 0 |
| `mul_pair` one rejection | 83 / 71 | 36 / 4 | 0 / 12 | 0 / 0 |
| `mul_shuffle` 31 rows | 1,404 / 668 | 636 / 3 | 0 / 75 | 120 / 120 |
| `weighted` 256 labels | 273 / 100 | 92 / 5 | 0 / 0 | 8 / 8 |
| `speculative` recovery | 5,406 / 1,097 | 2,295 / 7 | 0 / 0 | 272 / 272 |
| `spec_cdf` recovery | 284 / 101 | 98 / 8 | 0 / 0 | 10 / 10 |

**Weighted search.** Both implementations make eight table reads and execute 19 conditional jumps. Kuno also executes 16 conditional moves. Each search iteration reads four scalar slots and two array descriptors and writes four scalar slots. Clang keeps the loop state in registers. Kuno has zero spill accesses on this path. Of its 37 scalar writes, 17 are overwritten before a read, including seven writes each to `lo` and `hi` inside the loop.

**Shuffle.** Both versions of `mul_shuffle` consume 15 tape words, read and write 60 array elements each and execute zero divisions. Kuno's 636 frame accesses comprise 347 scalar accesses, 90 spill accesses and 199 descriptor loads. The same array pointer is loaded 120 times and its length 79 times. Clang loads each once and uses the stack for other state.

**Follow-up.** These traces motivated the [Phase 9.8 write-back and buffer schedules](schedules.md#archived-comparisons). The original recipes still reproduce the comparison on this page. Compare the [9.11 loop report](../../bench/results/phase911-x64/comparison.html) and the [9.12 instruction selection report](../../bench/results/phase912-x64/comparison.html) on the same probes. The [9.12 results](schedules.md#archived-comparisons) explain the cost of early register allocation on the acceptance path.

## What was checked?

[Unicorn replay](../../scripts/x64_replay.py) checked 702 [Lean inputs](../../bench/results/phase975-x64/vectors.csv.gz) and 20 [targeted probes](../../bench/results/phase975-x64/probes.csv) on each object. Both received identical frames, tapes and buffers. Each result had to match the expected status, cursor, fields and final buffers, preserve caller memory and satisfy the return and saved-register checks. Private scalar and spill cells are scratch at this interface. Clang can also use 128 bytes below the incoming stack pointer. The C baseline has differential tests. The [Lean compiler theorem](../compiler.md) covers Kuno under Kraken semantics.

Memory counts track actual addresses. A frame includes scalar slots, buffer lengths and pointers, expression spills and output fields. Stack, tape, array data and the return address are separate. A scalar write counts as overwritten when another complete write to that 64-bit slot occurs before any intervening access. The final write to a slot never counts. The `case` column for Lean inputs is the one-based line number in `kuno-compiled.jsonl`.

## How sensitive are the CPU models?

The [160 LLVM-MCA runs](../../bench/results/phase975-x64/models.csv) model each probe once per implementation, CPU and memory assumption. For `weighted` with 256 labels, the predicted cycles change substantially with memory ordering.

| Model | Loads may pass older stores | Loads wait for older stores |
|---|---:|---:|
| Intel Skylake | 62 / 53 | 236 / 53 |
| AMD Zen 3 | 64 / 46 | 225 / 46 |

The driver presents the executed instructions in order for one iteration, keeps branch operations with placeholder destinations and normalizes alignment NOPs. The model receives no trace addresses. [LLVM-MCA](https://llvm.org/docs/CommandGuide/llvm-mca.html) omits branch prediction, cache misses and store-to-load forwarding. The two `-noalias` settings illustrate sensitivity. Neither supplies a timing bound. The CSV also records micro-ops, theoretical block throughput and execution resource pressure. Native x86-64 timing remains open.

## Reproduce

Run from the repository root with Clang and an x86-capable `objdump`. The standard check exercises static analysis on a size-selected object. The standalone command defaults to the saved Phase 9.7 choices.

```sh
./scripts/check.sh
python3 bench/performance/assembly.py --output .lake/build/asm-static
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/assembly.py --mca --output .lake/build/asm975
```

`--mca` uses `llvm-mca` on the path or accepts its executable path. The archived run used LLVM 17.0.6 with `--cpus skylake znver3`. Replace `--mca` with `--trace` for checked traces and the offline report alone. Supply `--selection path/to/selection.json` to rebuild another policy or `--object path/to/selected.o` to inspect an existing 11-entry object. Use a fresh output directory for each comparison.

The [driver](../../bench/performance/assembly.py) saves both disassemblies, per-probe listings under `annotated/` and `comparison.html` in the output directory. The [manifest](../../bench/results/phase975-x64/manifest.json) records compiler flags, versions and SHA-256 digests of the objects and inputs.
