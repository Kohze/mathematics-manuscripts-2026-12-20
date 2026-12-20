"""One-jump example in Theorem 7. Requires mpmath. No simulation or sample generation."""
from mpmath import mp

def test(k, t):
    n = 10**k
    R = mp.sqrt(mp.log(n))
    a = t * mp.sqrt(n) * R
    u = 1/a**3
    assert u*a**2 < 1 and a > 1
    bulk = mp.sqrt((1-u*a*a)/(1-u))
    variance = (1-u)*bulk**2 + u*a**2
    third = (1-u)*bulk**3 + u*a**3
    assert mp.almosteq(variance, 1) and third <= 2
    m = (n*u/2)*mp.exp((n-1)*mp.log1p(-u))
    # Solve P(Z>=z)=m on a log scale to avoid cancellation and underflow.
    logtail = lambda z: mp.log(mp.erfc(z/mp.sqrt(2))/2)
    z = mp.findroot(lambda x: logtail(x)-mp.log(m),R)
    assert abs(logtail(z)-mp.log(m)) < mp.eps**mp.mpf('0.7')
    tail_mean = mp.exp(-z*z/2)/(m*mp.sqrt(2*mp.pi))
    bound = 2*m*max(t*R-tail_mean,0)**2
    units = 1/(mp.sqrt(n)*R)
    limiting_coefficient = (mp.mpf(t)-1)**2/t**3
    return bound/units, limiting_coefficient

print('log10_n,t,normalized_lower_bound,limit_for_this_family')
for k in (3,6,12,30,100,1000,10000):
    for t in (2,3,4):
        mp.dps=55
        first,lim = test(k,t)
        mp.dps=100
        second,lim = test(k,t)
        assert abs(first-second)<mp.mpf('1e-40')
        assert second <= lim
        print(k,t,mp.nstr(second,14),mp.nstr(lim,14),sep=',')
