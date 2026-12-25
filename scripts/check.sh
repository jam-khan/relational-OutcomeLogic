#!/usr/bin/env bash
# Check the build, axioms, proof dependencies, test vectors, docstrings and theorem index.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/check-structure.py
lake build Kuno CompilerTests

if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b' \
    Kuno/ Kuno.lean bench/proofs/ tests/; then
  echo "FAIL: sorry/admit found" >&2
  exit 1
fi
lake env lean tests/AxiomGate.lean
lake env lean tests/DerivationGate.lean
python3 bench/proofs/run.py --check
python3 bench/proofs/run.py --reservoir --check
lake env lean tests/DocGate.lean
lake env lean -DwarningAsError=true tests/SamplingGate.lean
lake env lean --run tests/LanguageGate.lean
lake env lean --run tests/X64Gate.lean
lake env lean --run tests/ScheduleGate.lean
lake env lean --run tests/CompilerGate.lean
lake env lean --run tests/CompilerGate.lean --transfer
lake env lean --run tests/CompilerGate.lean --rewrites
lake env lean --run tests/CompilerGate.lean --epochs
lake env lean --run tests/CompilerGate.lean --choices
python3 bench/performance/multinomial.py --vectors .lake/build/kuno-choices.jsonl > .lake/build/check-precision.csv
cmp bench/results/multinomial/precision.csv .lake/build/check-precision.csv
lake env lean --run tests/CompilerGate.lean --subsets
if command -v clang >/dev/null 2>&1; then
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-compiled-x64.S \
    -o .lake/build/kuno-compiled-x64.o
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-pack-x64.S \
    -o .lake/build/kuno-pack-x64.o
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-vector-x64.S \
    -o .lake/build/kuno-vector-x64.o
  case "$(uname -sm)" in
    "Darwin arm64"|"Linux x86_64"|"Linux aarch64")
      vector_sources=(bench/performance/runner/vector.c)
      if [[ "$(uname -sm)" == "Linux x86_64" ]]; then
        vector_sources+=(.lake/build/kuno-vector-x64.o)
      fi
      clang -std=c11 -O3 -Wall -Werror "${vector_sources[@]}" \
        -o .lake/build/kuno-vector-bench
      .lake/build/kuno-vector-bench --check
      ;;
  esac
  clang -target x86_64-unknown-linux-gnu -O3 -std=c11 -ffreestanding -Wall -Werror \
    -I.lake/build -c clients/epoch.c -o .lake/build/kuno-epoch.o
  if command -v objdump >/dev/null 2>&1; then
    case "$(uname -sm)" in
      "Darwin arm64"|"Linux x86_64"|"Linux aarch64")
        python3 bench/performance/run.py --check
        python3 bench/performance/stress.py
        python3 bench/performance/rewrites.py --check
        python3 bench/performance/epochs.py --check
        python3 bench/performance/subsets.py --check
        python3 bench/performance/choices.py --check
        # Smoke-test both transfer pools and all C references. Ignore the timings.
        transfer=.lake/build/check-transfer
        mkdir -p "$transfer"
        python3 bench/performance/schedules.py --transfer > "$transfer/schedules.json"
        python3 bench/performance/optimize.py --transfer --scratch --control allocation --rounds 1 \
          --schedules "$transfer/schedules.json" --output "$transfer" > "$transfer/smoke.log"
        python3 bench/performance/optimize.py --scratch --apply "$transfer/selection.json" --output "$transfer/replay"
        cmp "$transfer/selected.o" "$transfer/replay/selected.o"
        # Exercise the selector and reproduce the object from just the saved choices.
        plans=.lake/build/check-plans
        python3 bench/performance/schedules.py --through samplers > .lake/build/check-schedules.json
        python3 bench/performance/optimize.py --schedules .lake/build/check-schedules.json \
          --control allocation --scratch --objective size --output "$plans"
        python3 bench/performance/optimize.py --scratch --apply "$plans/selection.json" --output "$plans/replay"
        cmp "$plans/selected.o" "$plans/replay/selected.o"
        python3 bench/performance/assembly.py --object "$plans/selected.o" --output "$plans/assembly"
        ;;
    esac
  fi
fi
python3 bench/performance/cross.py --report bench/results/stage-x64
python3 bench/performance/choices.py --report bench/results/choices-m4
python3 bench/performance/selection.py --report bench/results/selection-m4
python3 bench/performance/selection.py --report bench/results/selection-m4/standard
python3 bench/performance/audit.py --check .lake/build/kuno-samplers.txt
python3 bench/proofs/run.py --report bench/results/proof-study
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
python3 scripts/check-docs.py
echo "OK: build, axioms, derivations, source and generated x86-64 execution, documentation and theorem index checked"
