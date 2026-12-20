"""Exact rational controls for the bipartite-block manuscript."""
from fractions import Fraction as F
from math import isqrt, comb
from itertools import permutations, combinations_with_replacement
from collections import Counter

def atan_bound(q,n):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))

def sqrt_bounds(x):
    S=10**45
    a=isqrt(x.numerator*S*S//x.denominator)
    assert a*a*x.denominator <= x.numerator*S*S < (a+1)**2*x.denominator
    return F(a,S),F(a+1,S)

pi_lo=16*atan_bound(5,40)-4*atan_bound(239,41)
pi_hi=16*atan_bound(5,41)-4*atan_bound(239,40)
assert pi_lo < pi_hi
ip_lo=sqrt_bounds(1/pi_hi)[0]
ip_hi=sqrt_bounds(1/pi_lo)[1]
rt_lo,rt_hi=sqrt_bounds(F(2))

def exp_polynomial(y,k):
    # Taylor polynomial for exp(-y), lower at odd k and upper at even k.
    assert y>=0
    term=F(1)
    out=term
    for i in range(1,k+1):
        term*=-y/i
        out+=term
    return out

def int_poly(x,k):
    # Integral from zero to x of the Taylor polynomial for exp(-s*s).
    assert x>0
    t=x
    out=t
    for j in range(1,k+1):
        t*=-x*x/j
        out+=t/(2*j+1)
    return out

def tail(x):
    # Standard Gaussian survival at sqrt(2)*x.
    lo,hi=int_poly(x,159),int_poly(x,160)
    assert 0<lo<hi
    return F(1,2)-ip_hi*hi,F(1,2)-ip_lo*lo

def v_bounds(d):
    assert d>=2
    T=[tail(d*j/2) for j in range(1,5)]
    # For j>=5, j*Q(jd/sqrt(2)) <= exp(-j*j*d*d/4)/(d*sqrt(pi)).
    # The ratio is at most exp(-11) < 1/2.
    rem=8*d*ip_hi*exp_polynomial(25*d*d/4,220)
    assert 0<rem<F(1,10**13)
    return (4*d*d*sum(j*t[0] for j,t in enumerate(T,1)),
            4*d*d*sum(j*t[1] for j,t in enumerate(T,1))+rem)

def constants():
    lo,hi=F('2.46537919'),F('2.46537920')
    assert v_bounds(lo)[0]>1+F(5,10**9)
    assert v_bounds(hi)[1]<1-F(1,10**9)
    print('V(2.46537919) > 1+5/10^9, V(2.46537920) < 1-1/10^9')
    print('Exact interval for d*/4: (0.6163447975, 0.6163448000)')
    phi_upper=lambda x: ip_hi/rt_lo*exp_polynomial(x*x/2,80)
    for t in (F('1.5'),F(2)):
        assert 8*t*sqrt_bounds(t)[0]*ip_lo/rt_hi*exp_polynomial(t/2,79)/(1+t)>F('1.10')
    u,v=F('.45'),F('1.3')
    assert ip_hi*exp_polynomial(v*v/4,80)<F('.375')
    assert tail(v/2)[0]>F('.15')
    assert 4*u-2*v-u*u*v<0
    assert (v-2*u+u*u*v+(4+u*u)*F('.375')+
            (4*u-2*v-u*u*v)*F('.15')) < F('2.1')
    d=F('1.9')
    assert d/4+F('2.1')**2/(18*d)<F('.604')<lo/4
    assert d/rt_hi>F('1.34')
    assert phi_upper(F('2.68'))<F('.012')
    assert 2*ip_hi/rt_lo*exp_polynomial(F(1),80)<F('.3')
    assert F(8,3)*exp_polynomial(5*F('1.34')**2/2,80)<F('.04')
    assert F('2.68')**2*F('.012')<F('.087')
    assert 4*rt_hi*(F('.3')+F('.087')/F('.96'))-F(2,3)<F('1.6')
    assert 8*rt_hi*d**3*3*F('.012')/F('.96')<3
    assert F(3,2)*F('1.6')*3<=F('7.2')<18*d/4
    print('Root, Mills endpoint, skewness and lattice-deficit numerical inequalities passed')

def calls():
    cases=0
    for n in range(2,7):
        for row in combinations_with_replacement(range(-2,3),n):
            upper=[a-b for a,b in zip(row,reversed(row))]
            def call(z,k):
                return sum(max(u-k,0) for u in z)
            for col in set(permutations(row)):
                values=[a-b for a,b in zip(row,col)]
                deficits=[call(upper,k)-call(values,k) for k in range(-4,5)]
                assert min(deficits)>=0
                for a in range(2,5):
                    rhs=sum(((k+1)**a-2*k**a+(k-1)**a)*v
                            for k,v in zip(range(-4,5),deficits))
                    assert sum(x**a-y**a for x,y in zip(upper,values))==rhs
                cases+=1
    print(cases,'integer couplings passed call dominance and second-difference identities')

def finite_blocks():
    total=0
    for m in (8,13,31,64,127,256):
        weights=[comb(m,i) for i in range(m+1)]
        for k in range(1,min(21,m+1)):
            law=Counter()
            for residue in range(k):
                row=list(range(residue,m+1,k))
                remaining=[weights[i] for i in row]
                # Couple opposite weighted quantiles by exact counts.
                j=len(row)-1
                for i in row:
                    now=weights[i]
                    while now:
                        assert j>=0
                        q=min(now,remaining[j])
                        if q:
                            law[i,row[j]]+=q
                        remaining[j]-=q
                        now-=q
                        if remaining[j]==0:
                            j-=1
            assert all((i-j)%k==0 and law[j,i]==c for (i,j),c in law.items())
            assert [sum(c for (i,j),c in law.items() if i==a)
                    for a in range(m+1)]==weights
            assert sum(law.values())==2**m
            total+=1
    print(total,'weighted binomial residue couplings passed marginal, symmetry and spacing tests')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    constants()
    calls()
    finite_blocks()
    print('All checks passed. These finite controls do not certify the asymptotic arguments.')
