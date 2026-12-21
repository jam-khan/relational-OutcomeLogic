"""Repository paths for the performance tools, independent of the working directory."""

from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = ROOT / ".lake/build"
RESULTS = HERE.parent / "results"
UPSTREAM = HERE.parent / "upstream"


def digest(path):
    """Hash large input fixtures without reading them into memory all at once."""
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()
