"""Exact integer verification of the local SU(2) plaquette bound in note 392.
No numerical optimizer required. Run from any path with Python >=3.10.
"""
from itertools import product
from math import prod, isqrt, lcm
from pathlib import Path
import json
from collections import Counter
cases = [[[1000,1138,1030,830,654,650],[13,25],[4]],[[1000,1190,1038,802,574,412],[17,30],[1,2,3,4]]]
here=Path(__file__).parent
filename=here/'spin392.json'
def shapes(m):
    for n in product(range(21),repeat=m):
        if any(n) and all(t[i:]+t[:i]>=n for i in range(m) for t in (n,n[::-1])):
            yield n
def calc(n,W):
    m=len(n)
    d=tuple(i+1 for i in n)
    N=sum(i*i-1 for i in d)
    Z=N*prod(W[i] for i in n)
    steps=[]
    for s in product(*[[-1,1] if i else [1] for i in n]):
        a=abs(m-sum(x*y for x,y in zip(s,d)))*prod(W[i+j] for i,j in zip(n,s))
        if a: steps.append((s,a))
    return Z,steps
def boxes(n,steps):
    m=len(n)
    d=[x+1 for x in n]
    # At a corner j, twice the spin-dot-product eigenvalue in the chosen units is
    # c(c+2) - n[j](n[j]+2) - n[j-1](n[j-1]+2). Here we use half that difference.
    ext=[sorted({-min(i,j)*(max(i,j)+2),i*j}) for i,j in zip(n,n[-1:]+n[:-1])]
    corners=list(product(*ext))
    den=[]
    cols=[]
    for s,_ in steps:
        v=[x+y for x,y in zip(d,s)]
        den.append((1<<(m+2))*prod(d)*prod(v))
        cols.append([prod(v[j]*v[j-1]-s[j]*s[j-1]*A[j] for j in range(m)) for A in corners])
    return den,cols
def cert(Z,steps,den,cols,z,top,bot):
    # Square the weighted Cauchy bound. Every expression here is integral.
    if len(z)!=len(steps) or not all(type(t)==int and t>0 for t in z):return False
    h=[t*d for t,d in zip(z,den)]
    D=lcm(*h)
    A=sum(a*t for (_,a),t in zip(steps,z))
    coeff=[a*(D//b) for (_,a),b in zip(steps,h)]
    B=max(sum(x*y for x,y in zip(coeff,row)) for row in zip(*cols))
    return bot**2*A*B<=top**2*Z**2*D
def prove(case,extra,generate=None):
    weights,(top,bot),dimensions=cases[case]
    W=weights+[weights[-1]]*18
    assert W[0]==1000 and len(weights)==6 and min(W)>0
    assert all(5*max(a,b)<=7*min(a,b) for a,b in zip(W,W[1:]))
    # max label >=21 gives local energy >=483 and at least one ratio identically one.
    assert 16*(483+20)*7**6*bot**2<=483**2*5**6*top**2
    count=Counter()
    for m in dimensions:
        for n in shapes(m):
            Z,S=calc(n,W)
            if bot**2*sum(a*a for s,a in S)<=top**2*Z**2:
                count['operator']+=1
                continue
            den,B=boxes(n,S)
            z=[max(1,isqrt((10**18*sum(col))//(len(col)*h))) for col,h in zip(B,den)]
            if cert(Z,S,den,B,z,top,bot):
                count['corners']+=1
                continue
            key=str((case,n))
            if generate:extra[key]=generate(Z,S,den,B)
            if not cert(Z,S,den,B,extra[key],top,bot):raise RuntimeError(('failed',key))
            count['witness']+=1
    print(case,weights,(top,bot),dict(count),sum(count.values()),flush=True)
    return count['witness']
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    extra=json.loads(filename.read_text())
    assert sum(prove(case,extra) for case in range(2))==len(extra)
    print('Exact checks passed.')
