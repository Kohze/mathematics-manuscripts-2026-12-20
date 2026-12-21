"""Optional regeneration. The verifier uses integer arithmetic on the saved witnesses."""
from spin392 import filename,prove
import json, numpy as np

def gen(Z,S,den,B):
    b=(np.array(B,dtype=float).T/den)
    q=np.array([a for s,a in S],float)/Z
    l=len(b)
    p=np.ones(l)/l
    for _ in range(5000):
        z=np.sqrt(p@b)
        g=b@(q/z)
        if g.max()-q@z<1e-8: break
        p=p*g**2
        p/=p.sum()
    return [max(1,round(float(x)*1e9)) for x in z]
if __name__=='__main__':
    extra={}
    for i in range(2):prove(i,extra,gen)
    filename.write_text(json.dumps(extra,indent=1))
