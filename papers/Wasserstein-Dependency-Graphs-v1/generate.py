"""Produce rational primal/dual certificates for the p=3 large-budget slope."""
import json, csv, warnings
from pathlib import Path
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import minimize

out = Path(__file__).resolve().parent
def solve(i,G):
    n=len(G)
    A=sorted(tuple(sorted(a)) for a in nx.find_cliques(G))
    M=np.array([[float(j in a) for a in A] for j in range(n)])
    k=len(A)
    def val(t):
        return -np.sum(np.maximum(M@t,1e-90)**(2/3))
    def grad(t):
        return (-2/3)*M.T@np.maximum(M@t,1e-90)**(-1/3)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',RuntimeWarning)
        res=minimize(val,np.full(k,1/k),jac=grad,method='SLSQP',
            constraints=[dict(type='eq',fun=lambda t:sum(t)-1,jac=lambda t:np.ones(k))],
            bounds=[(1e-14,1)]*k,options={'ftol':1e-14,'maxiter':500})
    t=np.maximum(1e-14,res.x)
    t=t/t.sum()
    t[t<2e-6]=0
    t/=t.sum()
    # Refine the positive coordinates without trusting the optimizer for the bounds.
    for _ in range(12):
        b=M@t
        g=M.T@b**(-1/3)
        active=np.flatnonzero(t>1e-8)
        idx=active[t[active].argmax()]
        other=active[active!=idx]
        if len(other)==0: break
        A0=M[:,other]-M[:,[idx]]
        step=np.linalg.lstsq(A0.T@(b[:,None]**(-4/3)*A0),3*(g[other]-g[idx]),rcond=1e-12)[0]
        if np.max(abs(step))<1e-15: break
        v=t.copy()
        v[other]+=step
        v[idx]-=sum(step)
        if min(v)<0: break
        t=v
    b=M@t
    assert min(b)>0
    K=10**14
    z=[max(1,round(K*x**(-1/3))) for x in b]
    x=[[max(0,int(K*(t[g]/b[j])**(1/3))-2) for j in a] for g,a in enumerate(A)]
    mass=[sum(row[a.index(j)]**3 for a,row in zip(A,x) if j in a) for j in range(n)]
    assert max(mass)<=K**3
    L=Q(sum(sum(row)**3 for row in x),n*K**3)
    R=max(sum(z[j] for j in a) for a in A)
    U=sum(Q(R**2,y*y) for y in z)/n
    assert L<=U
    return {'atlas':i,'n':n,'edges':sorted([sorted(e) for e in G.edges()]),'cliques':A,'scale':K,
            'primal':x,'dual':z,'lo':str(L),'hi':str(U)}
if __name__=='__main__':
    data=[solve(i,G) for i,G in enumerate(nx.graph_atlas_g()) if i]
    (out/'certificates.json').write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')
    with (out/'slopes.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['atlas','vertices','edges','max_clique','lower_approx','upper_approx','gap_approx'])
        for d in data:
            l,r=Q(d['lo']),Q(d['hi'])
            w.writerow([d['atlas'],d['n'],len(d['edges']),max(map(len,d['cliques'])),float(l),float(r),float(r-l)])
    print('Largest absolute gaps',sorted([(float(Q(d['hi'])-Q(d['lo'])),d['atlas']) for d in data],reverse=True)[:5])
