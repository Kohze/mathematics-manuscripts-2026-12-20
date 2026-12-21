"""Verify the collection from its own directory. Python 3.9 or later."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

HOME = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_files():
    seen = set()
    for line in (HOME/"SHA256SUMS").read_text("ascii").splitlines():
        want, name = line.split("  ", 1)
        path = (HOME/name).resolve()
        require(HOME in path.parents and name not in seen, "Unexpected entry " + name)
        require(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == want,
                "Missing or changed file " + name)
        seen.add(name)
    catalog = json.loads((HOME/"inventory.json").read_text("utf8"))
    for row in catalog["papers"]:
        for key in ["pdf", "tex"]:
            name = row[key]["path"]
            require(name in seen and row[key]["sha256"] == hashlib.sha256(
                (HOME/name).read_bytes()).hexdigest(), "Catalog mismatch for " + name)
    print("Verified", len(seen), "file hashes for", len(catalog["papers"]), "papers.")
    return catalog


def compile_all(catalog):
    with tempfile.TemporaryDirectory() as work:
        for record in catalog["papers"]:
            path = HOME/record["tex"]["path"]
            for _ in range(3):
                result = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                    "-output-directory=" + work, path.name], cwd=path.parent, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT)
                if result.returncode:
                    raise SystemExit(result.stdout.decode("utf8", "replace")[-1400:])
            log = (Path(work)/(path.stem + ".log")).read_text("utf8", "replace")
            for fragment in ("undefined references", "undefined citations", "Missing character",
                             "Overfull", "Rerun to get cross-references right"):
                require(fragment not in log, path.name + " " + fragment)
            print("Compiled", path.name)


def python(*args):
    return [sys.executable, "-B", "-X", "utf8", *args]


def exact():
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    subprocess.run(python("verify.py"), env=env, cwd=HOME/"WilsonSpin", check=True)


def gpu():
    for path, name, helpers in [(HOME/"MatchedPlane", "benchmarks", []),
            (HOME/"WilsonSpin/research/visual", "audit393", ["spin392.py", "spin392.json"])]:
        with tempfile.TemporaryDirectory() as work:
            for src in [name + ".py", *helpers]:
                shutil.copyfile(path/src, Path(work)/src)
            subprocess.run(python(name + ".py"), cwd=work, check=True)
            observed = json.loads((Path(work)/(name + ".json")).read_text("utf8"))
            saved = json.loads((path/(name + ".json")).read_text("utf8"))
            print(name, "same JSON values" if saved == observed else
                  "completed with differences, inspect device and floating point results")


def lean(cache):
    for name in ("MatchedPlane", "WilsonSpin"):
        path = HOME/name
        if cache:
            subprocess.run(["lake", "update"], cwd=path, check=True)
            subprocess.run(["lake", "exe", "cache", "get"], cwd=path, check=True)
        if name == "MatchedPlane":
            command = ["lake", "env", "lean", "MatchedPlane.lean"]
            s = subprocess.check_output(command, cwd=path, encoding="utf8")
            def reports(text):
                return sorted(line.strip() for line in text.splitlines() if "depends on axioms:" in line)
            require(len(reports(s)) == 11 and reports(s) == reports((path/"verification.txt").read_text("utf8")),
                    "Mismatched Lean reports")
            print("MatchedPlane reports match.")
        else:
            subprocess.run(["lake", "env", *python("verify.py", "--lean")], cwd=path, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checks", action="store_true", help="Recompute the WilsonSpin integer checks")
    parser.add_argument("--gpu", action="store_true", help="Run both numerical examples with CuPy")
    parser.add_argument("--compile", action="store_true", help="Compile both papers in a temporary directory")
    parser.add_argument("--lean", action="store_true", help="Recompile the selected Lean files under Lake")
    parser.add_argument("--cache", action="store_true", help="Fetch mathlib dependencies for --lean")
    opts = parser.parse_args()
    catalog = verify_files()
    if opts.checks:
        exact()
    if opts.gpu:
        gpu()
    if opts.compile:
        compile_all(catalog)
    if opts.lean:
        lean(opts.cache)
