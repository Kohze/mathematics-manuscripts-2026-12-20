"""Replay the Lean package from this directory. Python 3.9+ and Elan are sufficient."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def run(*args, capture=False):
    env = os.environ.copy()
    env.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    env.setdefault("LEAN_NUM_THREADS", "3")
    result = subprocess.run(["lake", *args], cwd=HERE, env=env, check=True,
                            stdout=subprocess.PIPE if capture else None,
                            encoding="utf-8", errors="replace")
    return result.stdout


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Fetch the imported mathlib cache")
    parser.add_argument("--replay", action="store_true", help="Also replay every local proof module")
    opts = parser.parse_args()
    files = set()
    for row in (HERE/"SHA256SUMS").read_text("ascii").splitlines():
        digest, name = row.split("  ", 1)
        f = HERE/name
        require(f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest() == digest,
                "Modified or missing file " + name)
        files.add(f)
    mods = sorted((HERE/"TransportAudit").glob("*.lean"))
    require(set(mods) == {f for f in files if f.parent == HERE/"TransportAudit"}, "Module list changed")
    if opts.cache:
        imports = sorted({m for f in mods for m in re.findall(
            r"^import (Mathlib\.\S+)", f.read_text("utf-8"), flags=re.M)})
        run("exe", "cache", "get", *imports)
    run("build")
    output = run("env", "lean", "Check.lean", capture=True)
    records = sorted(line.strip() for line in output.splitlines() if line.strip())
    expected = sorted((HERE/"Axioms.txt").read_text("utf-8").splitlines())
    targets = re.findall(r"^#print axioms (\S+)", (HERE/"Check.lean").read_text("utf-8"), flags=re.M)
    require(records == expected, "Axiom report differs from the published report")
    pairs = [line.split(" depends on axioms: ") for line in records]
    require(sorted(name for name, _ in pairs) == sorted("'" + t + "'" for t in targets),
            "Checked declarations differ from the requested list")
    for name, used in pairs:
        require(used.startswith("[") and used.endswith("]") and
                set(used[1:-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                "Unexpected axioms for " + name)
    print("Axiom reports matched for", len(records), "named declarations.")
    if opts.replay:
        report = run("env", "leanchecker", "-v", "TransportAudit", capture=True)
        replayed = {l.split()[-1] for l in report.splitlines() if l.startswith("replaying ")}
        require(replayed == {"TransportAudit"} | {"TransportAudit." + f.stem for f in mods},
                "Unexpected set of replayed modules")
        print("Kernel replay passed for the root and", len(mods), "proof modules.")


if __name__ == "__main__":
    main()
