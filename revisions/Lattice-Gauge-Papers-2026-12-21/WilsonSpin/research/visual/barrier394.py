"""An integer obstruction for every product weight in note 392."""
from spin392 import boxes,calc
from math import isqrt
P=[(5802,653,693,202),(6693,701,196,113),(7042,676,94,65),
   (7400,590,60,30),(7700,550,40,22),(7800,520,35,20)]
T=10**5
def polys():
    out=[]
    for k,(a,b,c,d) in enumerate(P,1):
        p=[a,0,0,b,0,c,b,0,0,b,c,0,b,0,0,d]
        N,S=calc((k,)*4,[1]*10)
        D,B=boxes((k,)*4,S)
        row=[0]*5
        for (s,A),h,col in zip(S,D,B):
            E=sum(x*y for x,y in zip(p,col))
            row[s.count(1)]+=isqrt((T*T*A*A*E)//(h*sum(p)*N*N))
        out.append(row)
    return out
def force(num=516,den=1000,precision=10**6):
    v=precision
    out=[]
    s=0
    for row in reversed(polys()):
        def short(t):
            return den*sum(a*(s*t)**j*v**(8-2*j) for j,a in enumerate(row))>num*T*(t*v)**4
        low,high=0,2*v
        while low+1<high:
            mid=(low+high)//2
            if short(mid):low=mid
            else:high=mid
        assert short(low)
        s=low
        out.append(s)
    r,u=out[-1],out[-2]
    return out,den*r*r*(v**3+r*u*isqrt(v*v//3))>4*num*v**5
if __name__=='__main__':
    assert polys()==[[38081,19668,11706,0,14546],[20450,11696,3136,2384,10823],[13986,8056,1322,2704,8664],[10801,5808,680,2496,7334],[8774,4528,398,2268,6342],[7370,3708,280,2060,5575]]
    r,bad=force(precision=1000)
    assert r==[614,680,729,794,902,1139] and bad
    print('Lower coefficients and product obstruction verified.',r)
