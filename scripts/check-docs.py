#!/usr/bin/env python3
"""Check repository links and compile each documented Lean example independently."""

from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def check_guides() -> bool:
    docs = [ROOT / name for name in ("README.md", "GUIDE.md", "PROGRESS.md")]
    blocks = 0
    valid = True
    # Check the shared docs. Ignore personal notes and generated dependencies.
    if (ROOT / ".git").exists() and shutil.which("git"):
        tracked = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "*.md"], cwd=ROOT, text=True,
        )
        for name in tracked.split("\0"):
            if (ROOT / name).is_file() and ROOT / name not in docs:
                print(f"FAIL: extra tracked guide {name}", file=sys.stderr)
                valid = False
    for path in docs:
        if not path.is_file():
            print(f"FAIL: missing {path.name}", file=sys.stderr)
            valid = False
            continue
        text = path.read_text()
        for link in re.findall(r"\]\(([^ )]+)\)", text):
            if "://" in link:
                continue
            file, _, anchor = link.partition("#")
            target = path.parent / file if file else path
            if target.is_dir() and not anchor:
                continue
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


if __name__ == "__main__":
    sys.exit(0 if check_guides() else 1)
