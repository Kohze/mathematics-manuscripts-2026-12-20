"""Verify the exact bounds or recompile the Lean companion under Lake."""
import os,subprocess,sys,tempfile,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
proj=root/'research'
if not __debug__: raise RuntimeError('Assertions must be enabled.')
for name in ['spin392','barrier394']:
    subprocess.run([sys.executable,'-B','-S',str(proj/'visual'/(name+'.py'))],check=True)
if '--lean' in sys.argv:
    lean=os.environ.get('WILSON_LEAN','lean')
    ver=subprocess.check_output([lean,'--version']).decode().strip()
    if 'version 4.34.1' not in ver:raise RuntimeError(ver)
    print(ver)
    source=proj/'lean'
    log=(proj/'verification.log').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory() as work:
        env=os.environ.copy()
        env['LEAN_PATH']=work+os.pathsep+os.environ.get('LEAN_PATH','')
        for n,count in [('02_TorusTests',7),('392_SpinCost',5),('393_SpinTransfer',6),('394_ProductBarrier',2),('395_SignedZeros',5),('396_TraceWindow',5)]:
            p=source/(n+'.lean')
            res=subprocess.run([lean,'--root='+str(source),'-o',str(Path(work)/(n+'.olean')),str(p)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            text=res.stdout.decode('utf-8')
            lines=[a for a in text.splitlines() if 'depends on axioms' in a]
            if res.returncode or len(lines)!=count or not all(a in log for a in lines) or any(t in text for t in ('sorryAx','warning:','error:')):
                raise RuntimeError(text)
            print(p.name,hashlib.sha256(p.read_bytes()).hexdigest(),len(lines),'axiom reports',flush=True)
