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
lake env lean --run scripts/KunoGate.lean
python3 scripts/check-index.py
echo "OK: build, axioms, derivations, tactics, x86-64 execution, documentation and theorem index checked"
