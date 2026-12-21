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


def reproduce(catalog, strict):
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    for row in catalog["papers"]:
        for item in row["computations"]:
            path = HOME/item["program"]
            result = subprocess.run(python(path.name), cwd=path.parent, check=True, env=env,
                                    encoding="utf8", stdout=subprocess.PIPE)
            match = result.stdout == (HOME/item["record"]).read_text("utf8")
            print(item["program"], "matched" if match else "passed, printed output differs")
            if strict:
                require(match, "Text comparison failed for " + item["program"])


def lean(catalog, cache):
    for project in catalog["proof_projects"]:
        root = HOME/project["path"]
        command = python("verify.py", "--replay")
        if cache:
            command.append("--cache")
        subprocess.run(command, cwd=root, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checks", action="store_true", help="Run the verification and example programs")
    parser.add_argument("--strict", action="store_true", help="Run these programs and require matching text")
    parser.add_argument("--compile", action="store_true", help="Compile each paper in a temporary directory")
    parser.add_argument("--lean", action="store_true", help="Build and replay all five independent projects")
    parser.add_argument("--cache", action="store_true", help="Fetch mathlib caches for --lean")
    opts = parser.parse_args()
    catalog = verify_files()
    if opts.checks or opts.strict:
        reproduce(catalog, opts.strict)
    if opts.compile:
        compile_all(catalog)
    if opts.lean:
        lean(catalog, opts.cache)
