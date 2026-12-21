"""Exact interval certificate for the equal-variance example in Amplified Costs.

Python 3.9+ standard library only. Integer endpoints are multiples of 10^-26.
No floating point evaluation is used to prove an inequality.
"""
from fractions import Fraction as F
from math import isqrt


S = 10**26
N = 50000
END = 10


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def ceil(a, b):
    return -((-a) // b)


def arctan_bounds(n):
    # For arctan(1/n), the 20-term sum ends with a negative term.
    lo = sum((F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(20)), F(0))
    return lo, lo + F(1, 41*n**41)


def pi_bounds():
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    # tan(4 atan(1/5)) = 120/119. Subtracting atan(1/239)
    # yields tangent 1 at an angle between zero and pi/2.
    t = F(1, 5)
    for _ in range(2):
        t = 2*t/(1-t*t)
    require(t == F(120, 119) and (t-F(1, 239))/(1+t/239) == 1)
    return 16*a-4*d, 16*b-4*c


def exp_bound(square):
    # y = x^2/128 <= 25/32. Evaluate exp(-y), then square six times.
    y, r = divmod(square, 128)
    require(r == 0 and 0 <= 32*y <= 25*S)
    term_lo = term_hi = lo = hi = S
    for j in range(1, 23):
        term_lo = term_lo*y//(j*S)
        term_hi = ceil(term_hi*y, j*S)
        if j % 2:
            lo, hi = lo-term_hi, hi-term_lo
        else:
            if j < 22:
                lo += term_lo
            hi += term_hi
    require(0 < lo <= hi)
    for _ in range(6):
        lo = lo*lo//S
        hi = ceil(hi*hi, S)
    return lo, hi


def certificate():
    pl, ph = pi_bounds()
    ql, qh = int(2*S/ph), ceil(2*S*pl.denominator, pl.numerator)
    require(F(3, 5) < F(ql, S) < F(qh, S) < F(7, 10))
    ml, mh = isqrt(ql*S), isqrt(qh*S)+1
    lows, highs = [0]*3, [0]*3
    for i in range(N):
        # x = (2 i + 1) END / (2 N). Its square is exact at this scale.
        sq, rem = divmod(S*((2*i+1)*END)**2, (2*N)**2)
        require(rem == 0)
        el, eh = exp_bound(sq)
        bl, bh = isqrt((sq+ql)*S), isqrt((sq+qh)*S)+1
        # Integrate the density of |G| times B, 1/B and B^3.
        vals = [(bl, bh), (S*S//bh, ceil(S*S, bl)),
                (bl*(sq+ql)//S, ceil(bh*(sq+qh), S))]
        for j, (lo, hi) in enumerate(vals):
            lows[j] += ml*el*lo
            highs[j] += mh*eh*hi
    # Uniform second derivative bound 320 on [0,10], proved in the paper.
    error = F(320*END**3, 24*N**2)
    # 6 integral_10^infty x^3 exp(-x^2/2) dx = 612 exp(-50).
    # e^5 > 100 by its first seven Taylor terms.
    require(1+5+F(25,2)+F(125,6)+F(625,24)+F(3125,120)+F(15625,720) > 100)
    tail = F(612, 100**10)
    lows = [F(x*END, N*S**3)-error for x in lows]
    highs = [F(x*END, N*S**3)+error+tail for x in highs]
    return lows, highs


def display(lo, hi):
    u = 10**8
    a = (lo.numerator*u)//lo.denominator
    b = ceil(hi.numerator*u, hi.denominator)
    return f"[{a//u}.{a%u:08d}, {b//u}.{b%u:08d}]"


def main():
    lows, highs = certificate()
    print("Midpoint intervals:", N, "  Fixed-point scale:", S)
    for name, lo, hi in zip(("E B", "E (1/B)", "E B^3"), lows, highs):
        require(0 < lo <= hi)
        print(name, display(lo, hi))
    ml, mh = F(120003, 100000), F(120006, 100000)
    n, q = F(92268, 100000), F(2577, 1000)
    require(ml < lows[0] and highs[0] < mh and n < lows[1] and highs[2] < q)
    t = F(1, 24)
    change = t*(1/ml-n)+3*t*t*q/(4*(1-t)*ml**4)
    require(change < 0)
    bound = mh + F(3, 10)*change
    require(bound < F(2399, 2000) < F(6, 5) < ml)
    print("Upper bound for the split trial:", display(bound, bound))
    print("Certified: J_1(1/24) < 2399/2000 < 6/5 < J_1(0)")


if __name__ == "__main__":
    main()
