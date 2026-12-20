#!/usr/bin/env bash
# Check the build, axioms, proof dependencies, tactics, docstrings and theorem index.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/check-structure.py
lake build

if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b' \
    RelationalOutcomeLogic/ RelationalOutcomeLogic.lean Kuno/ Kuno.lean; then
  echo "FAIL: sorry/admit found" >&2
  exit 1
fi
lake env lean scripts/AxiomGate.lean
lake env lean scripts/DerivationGate.lean
python3 bench/proofs.py --check
python3 bench/proofs.py --reservoir --check
lake env lean scripts/DocGate.lean
lake env lean --run scripts/LanguageGate.lean
lake env lean --run scripts/KunoGate.lean
lake env lean --run scripts/ScheduleGate.lean
lake env lean --run scripts/CompilerGate.lean
lake env lean --run scripts/CompilerGate.lean --transfer
lake env lean --run scripts/CompilerGate.lean --rewrites
lake env lean --run scripts/CompilerGate.lean --epochs
lake env lean --run scripts/CompilerGate.lean --choices
lake env lean --run scripts/CompilerGate.lean --subsets
if command -v clang >/dev/null 2>&1; then
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-compiled-x64.S \
    -o .lake/build/kuno-compiled-x64.o
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-pack-x64.S \
    -o .lake/build/kuno-pack-x64.o
  clang -target x86_64-unknown-linux-gnu -c .lake/build/kuno-vector-x64.S \
    -o .lake/build/kuno-vector-x64.o
  case "$(uname -sm)" in
    "Darwin arm64"|"Linux x86_64"|"Linux aarch64")
      vector_sources=(bench/vector.c)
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
        python3 bench/run.py --check
        python3 bench/stress.py
        python3 bench/rewrites.py --check
        python3 bench/epochs.py --check
        python3 bench/subsets.py --check
        python3 bench/choices.py --check
        # Smoke-test both transfer pools and all C references. Ignore the timings.
        transfer=.lake/build/check-transfer
        mkdir -p "$transfer"
        python3 bench/schedules.py --transfer > "$transfer/schedules.json"
        python3 bench/optimize.py --transfer --scratch --control phase913 --rounds 1 \
          --schedules "$transfer/schedules.json" --output "$transfer" > "$transfer/smoke.log"
        python3 bench/optimize.py --scratch --apply "$transfer/selection.json" --output "$transfer/replay"
        cmp "$transfer/selected.o" "$transfer/replay/selected.o"
        # Exercise the selector and reproduce the object from just the saved choices.
        plans=.lake/build/check-plans
        python3 bench/schedules.py --phase914 > .lake/build/check-schedules.json
        python3 bench/optimize.py --schedules .lake/build/check-schedules.json \
          --control phase913 --scratch --objective size --output "$plans"
        python3 bench/optimize.py --scratch --apply "$plans/selection.json" --output "$plans/replay"
        cmp "$plans/selected.o" "$plans/replay/selected.o"
        python3 bench/assembly.py --object "$plans/selected.o" --output "$plans/assembly"
        ;;
    esac
  fi
fi
python3 bench/cross.py --report bench/results/stage-x64
python3 bench/choices.py --report bench/results/choices-m4
python3 bench/proofs.py --report bench/results/proof-study
python3 bench/proofs.py --reservoir --report bench/results/reservoir-proofs
python3 scripts/check-index.py
echo "OK: build, axioms, derivations, tactics, source and generated x86-64 execution, documentation and theorem index checked"
