"""Exact integer checks for the root intervals in Transport Extremes.

Only the Python standard library is needed. No numerical root finder is
used. The output follows from bounds for the original two positive series.
"""
from fractions import Fraction as Q
import math

DEN = 10**80
MAX = 144


def ceildiv(x, d):
    return -((-x)//d)


def exp_minus(x):
    """Enclose exp(-x) in units 1/DEN by signed Taylor remainder."""
    assert 0 < x <= 10
    val = term = Q(1)
    for n in range(1, 145):
        term = -term*x/n
        val += term
    # Degree 144 gives an upper bound. The next term gives a lower bound.
    lo = val - term*x/145
    L = math.floor(DEN*lo)
    U = math.ceil(DEN*val)
    assert 0 < L <= U < DEN
    return L, U


def power(interval, n):
    """Outward rounded powering of a positive fixed-point interval."""
    x, y = interval
    a = b = DEN
    while n:
        if n & 1:
            a, b = a*x//DEN, ceildiv(b*y, DEN)
        x, y = x*x//DEN, ceildiv(y*y, DEN)
        n //= 2
    return a, b


def check_sign(s, level, p, sign):
    """Test s*T - level*S without any division by a theta sum."""
    t0 = t1 = s0 = s1 = 0
    base = exp_minus(s/2 if p == 1 else s)
    for j in range(1, MAX+1, 2 if p == 1 else 1):
        a, b = power(base, j*j)
        t0 += a
        t1 += b
        s0 += a//(j*j)
        s1 += ceildiv(b, j*j)
    # Cover all positive indices beyond MAX, including even ones.
    q = MAX+1
    numerator = power(base, q*q)[1]
    ratio = power(base, 2*q+1)[1]
    assert 0 <= ratio < DEN
    tail = ceildiv(DEN*numerator, DEN-ratio)
    s1 += tail
    t1 += tail
    assert 0 < s0 <= s1 and 0 < t0 <= t1
    lo = s*t0-level*s1
    hi = s*t1-level*s0
    assert lo <= hi
    assert (sign < 0 and hi < 0) or (sign > 0 and lo > 0), (s, level, p, lo, hi)


def interval_string(x, y, places=14):
    unit = 10**places
    def fmt(a):
        return f"{a//unit}.{a%unit:0{places}d}"
    return "["+fmt(math.floor(unit*x))+", "+fmt(math.ceil(unit*y))+"]"


# Each integer denotes the lower endpoint in units 10^(-14).
ROWS = [
    (10, 1,  3203127756229,  2874435582077),
    (3,  1, 24223653760546, 22241549151650),
    (2,  1, 43065508983151, 40226221012532),
    (1,  1, 98289487968313, 95973406938774),
    (1,  2,199940239557782,199624899257006),
    (1,  3,299998361446049,299972213059411),
    (1,  4,399999959987433,399998156645679),
]


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    for d, k, i, j in ROWS:
        bounds = []
        for p, q in enumerate((i,j), 1):
            lo = Q(q, 10**14)
            hi = Q(q+1, 10**14)
            check_sign(lo, Q(k,d), p, -1)
            check_sign(hi, Q(k,d), p, 1)
            bounds.append((lo,hi))
        (a,b),(c,e) = bounds
        assert Q(1) < a/e < b/c < Q(9,8)
        print(f"k/d={k}/{d}   s1 {interval_string(a,b)}   s2 {interval_string(c,e)}")
        print("  s1/s2",interval_string(a/e,b/c,12))
    assert 3*Q(29,5)*Q(87,100) <= Q(1,80)*300*Q(436,100)
    assert 3*12*Q(87,100) <= Q(1,1000)*4000*Q(98,10)
    for x, target in [(16*Q(314,100)**2/27,300), (4*Q(314,100)**2/3,4000)]:
        assert sum(x**j/math.factorial(j) for j in range(13)) > target
    print("All 28 strict signs and all 7 root ratios passed.")
    print("Taylor and tail estimates use only exact integer or rational arithmetic.")


if __name__ == "__main__":
    main()
