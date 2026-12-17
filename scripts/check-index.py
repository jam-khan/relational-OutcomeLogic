#!/usr/bin/env python3
"""Resolve the theorem index and migration targets, check local links and run Lean examples."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "docs" / "theorem-index.md"
MIGRATION = ROOT / "docs" / "migration.md"
NAME = re.compile(r"`((?:RelOL|OL)(?:\.[\w']+)+)`")


def rename_targets(text: str) -> list[str]:
    """Names after each arrow in a migration entry."""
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


def check_guides() -> bool:
    docs = [ROOT / "README.md", *sorted(INDEX.parent.glob("*.md"))]
    blocks = 0
    valid = True
    for path in docs:
        text = path.read_text()
        for link in re.findall(r"\]\(([^ )]+)\)", text):
            if "://" in link:
                continue
            file, _, anchor = link.partition("#")
            target = path.parent / file if file else path
            if target.is_file():
                if not anchor or target.suffix != ".md":
                    continue
                headings = re.findall(r"^#+ (.+)$", target.read_text(), re.MULTILINE)
                if any(re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") == anchor
                       for h in headings):
                    continue
            print(f"FAIL: {path.name}: broken link {link}", file=sys.stderr)
            valid = False
        # Each snippet must work using only the imports shown to the reader.
        for i, block in enumerate(re.findall(r"```lean\n(.*?)\n```", text, re.DOTALL), 1):
            blocks += 1
            result = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                cwd=ROOT, input=block + "\n", text=True, capture_output=True,
            )
            if result.returncode:
                print(f"FAIL: {path.name} example {i}\n{result.stdout}{result.stderr}", file=sys.stderr)
                valid = False
    if valid:
        print(f"documentation: local links in {len(docs)} files and {blocks} Lean examples checked")
    return valid


def main() -> int:
    indexed = NAME.findall(INDEX.read_text())
    names = list(dict.fromkeys(indexed + rename_targets(MIGRATION.read_text())))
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
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                            input=source, text=True)
    if result.returncode != 0:
        return 1
    print(f"theorem index: {len(names)} names present")
    return 0 if check_guides() else 1


if __name__ == "__main__":
    sys.exit(main())
