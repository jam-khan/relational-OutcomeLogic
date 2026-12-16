#!/usr/bin/env python3
"""Check that every declaration named in docs/theorem-index.md exists."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "docs" / "theorem-index.md"
NAME = re.compile(r"`(RelOL(?:\.[A-Za-z_][A-Za-z0-9_']*)+)`")


def rename_targets(text: str) -> list[str]:
    """Names after each `→` in the Renames bullets (`old → new; old → new`)."""
    items: list[str] = []
    for line in text.splitlines():
        if line.startswith("- "):
            items.append(line)
        elif line.startswith("  ") and items:
            items[-1] += " " + line.strip()
    names: list[str] = []
    for item in items:
        for part in item.split(";"):
            if "→" in part:
                names += NAME.findall(part.split("→", 1)[1])
    return names


def index_names() -> list[str]:
    names: list[str] = []
    text = INDEX.read_text()
    head, _, renames = text.partition("\n## Renames\n")
    names += NAME.findall(head)
    names += rename_targets(renames)
    return list(dict.fromkeys(names))


def main() -> int:
    names = index_names()
    if not names:
        print(f"FAIL: no names found in {INDEX}", file=sys.stderr)
        return 1
    literal = ", ".join(f'"{n}"' for n in names)
    source = f"""import RelationalOutcomeLogic
open Lean in
run_cmd do
  let env ← getEnv
  let missing := [{literal}].filter fun n => !env.contains n.toName
  unless missing.isEmpty do
    throwError "theorem index: missing {{missing}}"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
        path = Path(f.name)
    try:
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT)
    finally:
        path.unlink()
    if result.returncode != 0:
        return 1
    print(f"theorem index: {len(names)} names present")
    return 0


if __name__ == "__main__":
    sys.exit(main())
