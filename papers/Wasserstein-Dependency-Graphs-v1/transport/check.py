"""Compile SharpTransport and audit its declarations against the pinned Mathlib."""
import argparse, os, re, subprocess, hashlib, sys, tempfile
from pathlib import Path
src = Path(__file__).resolve().with_name('SharpTransport.lean')
expected = {'charge','segment_step','segment_inside','convex_anchor_bound','anchor_bound',
            'anchor','exterior','endpoint','pair_average','dual_projection','dual_transport',
            'sharp_radius','atom_lower'}
parser = argparse.ArgumentParser()
parser.add_argument('mathlib',type=Path,help='Pinned Mathlib git checkout with cached imports')
parser.add_argument('--fresh',action='store_true',help='Also replay transitive imports')
args = parser.parse_args()
root = args.mathlib.resolve()
env = dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.34.1')
def run(*cmd,cwd=root):
    p = subprocess.run(cmd,cwd=cwd,env=env,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout.strip()
rev = run('git','rev-parse','HEAD')
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Incorrect Mathlib revision')
print('Mathlib',rev)
version=run('lean','--version')
print(version)
if 'version 4.34.1' not in version: raise SystemExit('Incorrect Lean release')
print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name)
if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
    raise SystemExit('Inspect prohibited token')
paths=run('lake','env',sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])').splitlines()[-1].split(os.pathsep)
with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    env['LEAN_PATH']=os.pathsep.join([str(wd)]+[str((root/p).resolve()) for p in paths if p])
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j4','-DwarningAsError=true','-o','SharpTransport.olean',src.name,cwd=wd)
    print(out)
    reports=re.findall(r"'MarkovRates\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports}!=expected or len(reports)!=len(expected):
        raise SystemExit('Missing declaration report')
    for n,ds in reports:
        if set(map(str.strip,ds.split(',')))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected axioms for '+n)
    replay=run('leanchecker','-v',*(['--fresh'] if args.fresh else []),'SharpTransport',cwd=wd)
    if 'replaying SharpTransport' not in replay: raise SystemExit('Missing replay')
    print('replaying SharpTransport')
    print('Audit passed.',len(expected),'declarations. Fresh imports:',args.fresh)
