"""Repository paths for the performance tools, independent of the working directory."""

from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = ROOT / ".lake/build"
RESULTS = HERE.parent / "results"
UPSTREAM = HERE.parent / "upstream"
