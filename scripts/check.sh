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
lake env lean scripts/DocGate.lean
lake env lean --run scripts/LanguageGate.lean
lake env lean --run scripts/KunoGate.lean
lake env lean --run scripts/ScheduleGate.lean
lake env lean --run scripts/CompilerGate.lean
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
        # Exercise the selector and reproduce the object from just the saved choices.
        plans=.lake/build/check-plans
        python3 bench/schedules.py --phase910c > .lake/build/check-schedules.json
        python3 bench/optimize.py --schedules .lake/build/check-schedules.json \
          --control phase910a --scratch --objective size --output "$plans"
        python3 bench/optimize.py --scratch --apply "$plans/selection.json" --output "$plans/replay"
        cmp "$plans/selected.o" "$plans/replay/selected.o"
        python3 bench/assembly.py --object "$plans/selected.o" --output "$plans/assembly"
        ;;
    esac
  fi
fi
python3 scripts/check-index.py
echo "OK: build, axioms, derivations, tactics, source and generated x86-64 execution, documentation and theorem index checked"
