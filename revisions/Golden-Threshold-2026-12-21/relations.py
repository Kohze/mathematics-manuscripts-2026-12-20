"""Rigorous exclusion of short integer relations using exact integer certificates."""
from flint import fmpz_mat, arb, ctx
from certify import certify,tau,pi

def cert(label,xs):
    # All inputs use outward-rounded Arb balls. Integer rounding is checked.
    n=len(xs); M=10**100
    a=[int((u*M+arb(1)/2).mid().floor().unique_fmpz()) for u in xs]
    assert all(abs(u*M-i)<1 for u,i in zip(xs,a))
    basis=fmpz_mat([[int(i==j) for j in range(n)]+[a[i]] for i in range(n)])
    reduced,T=basis.lll(transform=True)
    assert abs(T.det())==1 and T*basis==reduced
    G=reduced*reduced.transpose()
    prev=1
    lower=[]
    for i in range(1,n+1):
        det=int(fmpz_mat([[G[j,k] for k in range(i)] for j in range(i)]).det())
        assert det>0
        lower.append(det//prev)
        prev=det
    # The last active orthogonal projection lower-bounds the squared norm.
    # A true height H relation gives a row combination of squared norm <= (n+n^2) H^2.
    from math import isqrt
    limit=isqrt((min(lower)-1)//(n+n*n))
    print(label, 'excluded integer height <=',limit)
    return limit

if __name__=='__main__':
    c=certify()
    ell=tau.log(); root=arb(5).sqrt()
    for d in (2,3,4,6,8,10):
        cert('polynomial degree <= '+str(d),[c**i for i in range(d+1)])
    for name,lst in [('golden',[arb(1),root,pi,ell,root*ell]),
                     ('powers',[arb(1),pi,pi**2,pi**4,root,ell]),
                     ('mixed',[arb(1),root,pi,pi**2,ell,root*ell,pi*ell,root*pi**2]),
                     ('extras',[arb(1),arb(1).exp(),arb(2).log(),pi,root,ell,arb(3).zeta()])]:
        cert('quotient '+name,lst+[c*u for u in lst])
