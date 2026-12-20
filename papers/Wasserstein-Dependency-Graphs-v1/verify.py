"""Verify p=3 certificates and exhaustive graph coverage using the standard library."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product, chain
from pathlib import Path
from math import factorial
from collections import defaultdict
import json
if not __debug__: raise RuntimeError('Run without -O')
data=json.loads(Path(__file__).with_name('certificates.json').read_text(encoding='utf8'))
seen=set()
totals=defaultdict(int)
counts=defaultdict(int)
largest=Q(0)
for rec in data:
    n=rec['n']
    assert 1<=n<=7
    edges={tuple(e) for e in rec['edges']}
    pairs=list(combinations(range(n),2))
    assert edges<=set(pairs) and len(edges)==len(rec['edges'])
    # An isomorphism preserves degree. Canonicalize over every degree-sorted ordering.
    deg=[sum(i in e for e in edges) for i in range(n)]
    classes=[[i for i in range(n) if deg[i]==d] for d in sorted(set(deg))]
    adj=[[int((min(i,j),max(i,j)) in edges) for j in range(n)] for i in range(n)]
    reps=[]
    for group in product(*(permutations(c) for c in classes)):
        perm=tuple(chain.from_iterable(group))
        reps.append(tuple(adj[perm[i]][perm[j]] for i,j in pairs))
    key=(n,min(reps))
    assert key not in seen
    seen.add(key)
    aut=reps.count(key[1])
    assert factorial(n)%aut==0
    totals[n]+=factorial(n)//aut
    counts[n]+=1
    # Certify both feasible points. Check every clique including singletons.
    cliques=[a for r in range(1,n+1) for a in combinations(range(n),r)
             if all(e in edges for e in combinations(a,2))]
    support=[tuple(a) for a in rec['cliques']]
    assert set(support)<=set(cliques) and len(set(support))==len(support)
    K=rec['scale']; x=rec['primal']; z=rec['dual']
    assert type(K)==int and K>0 and len(x)==len(support)
    assert len(z)==n and all(type(y)==int and y>0 for y in z)
    mass=[0]*n
    for a,row in zip(support,x):
        assert len(row)==len(a)
        for i,v in zip(a,row):
            assert type(v)==int and v>=0
            mass[i]+=v**3
    assert max(mass)<=K**3
    lo=Q(sum(sum(row)**3 for row in x),n*K**3)
    scale=max(sum(z[i] for i in a) for a in cliques)
    hi=sum(Q(scale**2,v*v) for v in z)/n
    assert lo==Q(rec['lo']) and hi==Q(rec['hi'])
    assert 0<=hi-lo<Q(1,10**11)
    largest=max(largest,hi-lo)
for n in range(1,8):
    assert totals[n]==2**(n*(n-1)//2)
    print(n,counts[n],totals[n])
print('All',len(data),'intervals verified. Worst gap < 1e-11; numerical size',float(largest))
