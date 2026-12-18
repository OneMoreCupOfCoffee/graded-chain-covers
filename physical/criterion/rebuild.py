"""Rebuild the classification from its Lean sources and replay every module."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
import check as ck


def main(dst):
    if dst.exists():
        raise SystemExit("choose a new output directory")
    ck.audit(dst, ck.root_modules + ["Classified"], "final")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: rebuild.py NEW_OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
