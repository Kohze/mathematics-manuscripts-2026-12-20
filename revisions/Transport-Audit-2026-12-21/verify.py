"""Check the distributed files and optionally rerun all six paper companions."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPERS = ["Transport-Arrays","Projection-Loss","Typical-Projections","Ordered-Costs","Scalar-Spectrum","Vector-Cells"]


def check(directory):
    total = 0
    for line in (directory/"SHA256SUMS").read_text("ascii").splitlines():
        digest, name = line.split("  ", 1)
        path = (directory/name).resolve()
        if directory not in path.parents or not path.is_file():
            raise SystemExit("Missing or unexpected file " + name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit("Checksum mismatch for " + name)
        total += 1
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--papers", action="store_true", help="Run the six manuscript companions")
    args = parser.parse_args()
    count = check(ROOT)
    for folder in PAPERS + ["lean"]:
        check(ROOT/folder)
    print("Verified", count, "distributed files and seven component manifests.")
    if not args.papers:
        return
    for folder in PAPERS:
        result = subprocess.run([sys.executable, "-B", "verify.py"], cwd=ROOT/folder, check=True,
                                stdout=subprocess.PIPE, encoding="utf-8")
        same = result.stdout == (ROOT/folder/"checks.txt").read_text("utf-8")
        print(folder, "passed.", "Output matches." if same else "Versions or numerical output differ.")
        if not same:
            print(result.stdout)


if __name__ == "__main__":
    main()
