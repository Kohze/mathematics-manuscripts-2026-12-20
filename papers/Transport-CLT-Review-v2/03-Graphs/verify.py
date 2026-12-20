"""Rational enclosures for the square-grid lower bound. Python 3, stdlib."""
from fractions import Fraction as F
from math import comb, factorial, isqrt


class I:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = interval(other)
        p = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo > 0
        return I(1/self.hi, 1/self.lo)

    def sqrt(self):
        scale = 10**36
        def floor(x):
            return isqrt(x.numerator * scale**2 // x.denominator)
        return I(F(floor(self.lo), scale), F(floor(self.hi)+1, scale))

    def show(self, label):
        scale = 10**12
        a = self.lo*scale // 1
        b = -((-self.hi)*scale // 1)
        print(f"{label} in [{a}, {b}] / {scale}")


def interval(x):
    return x if isinstance(x, I) else I(x)


def atan_inv(q):
    s = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(40))
    return I(s, s + F(1, 81*q**81))


pi = 16*atan_inv(5) - 4*atan_inv(239)
normalizer = (2*pi).sqrt().inv()
sqrt2 = I(2).sqrt()


def inside(j):
    # Integral of x^(2j) against the standard normal on [-2,2].
    # Degree 39 and 40 Taylor polynomials in x^2/2 bound exp(-x^2/2).
    def term(k):
        return F((-1)**k * 2**(2*j+k+2), factorial(k)*(2*j+2*k+1))
    s = sum(term(k) for k in range(40))
    return normalizer*I(s, s+term(40))


N = 9
mom = [inside(j) for j in range(4*N+1)]
outside = 1-mom[0]
phi2 = (mom[0]-mom[1])*F(1, 4)
B1 = (11+4*phi2-11*outside)*F(1, 36)
B1.show("B1")
(sqrt2*B1).show("sqrt(2) B1")


def qmoment(i):
    return outside + F(1, 3**(2*i))*sum(
        (-1)**j*comb(2*i, j)*mom[j] for j in range(2*i+1))


m = [I(1)] + [qmoment(i) for i in range(1, N+1)]
s = [F(1, 2**i)*sum(comb(i, j)*m[j]*m[i-j] for j in range(i+1))
     for i in range(N+1)]
cubic = sqrt2*((m[1]-outside)*F(1, 2) + F(2, 3)*phi2)
coef = F(1)
cell = I(0)
for i in range(N):
    cell += coef*(s[i]-s[i+1])
    coef *= F(4*i+1, 4*(i+1))
cell = cell*F(2, 3)*pi.sqrt().inv()
cubic.show("Cubic contribution")
cell.show("Cell lower estimate")
bound = cubic + cell
bound.show("Certified square-grid lower estimate")
assert bound.lo > F(45112, 100000)
assert bound.lo > F(107, 100)*(sqrt2*B1).hi
(I(10).sqrt()*F(1, 6)).show("B2 upper estimate")
(I(5).sqrt()*F(1, 6)).show("Iterated limit")
print("Passed. These checks cover the constants, not the limit theorems.")

# Direct tensor checks for Sections 14 and 17. Mix rotated orthonormal bases.
from itertools import product


def dot(u, v):
    return sum(a*b for a,b in zip(u,v))


def check_frame(rows):
    d = len(rows[0][0])
    assert all(dot(x,x)==1 for x,w,s in rows)
    for i,j in product(range(d), repeat=2):
        assert sum(w*x[i]*x[j] for x,w,s in rows)==int(i==j)
    energy = sum(sum(w*s*x[i]*x[j]*x[k] for x,w,s in rows)**2
                 for i,j,k in product(range(d),repeat=3))
    deficit = sum(w*v*dot(x,y)**2*(1-s*t*dot(x,y))
                  for x,w,s in rows for y,v,t in rows)
    assert energy+deficit==d and 0<=energy<=d
    for u,_,_ in rows:
        hs2 = sum(sum(w*s*dot(x,u)*x[i]*x[j] for x,w,s in rows)**2
                  for i,j in product(range(d),repeat=2))
        assert hs2<=1
    return deficit


count = 0
for d in [2,3,4]:
    basis = [tuple(F(i==j) for i in range(d)) for j in range(d)]
    assert check_frame([(v,1,1) for v in basis])==0
    for h in [F(0),F(1,3),F(1,2),F(1),F(2)]:
        c, s = (1-h*h)/(1+h*h), 2*h/(1+h*h)
        rotated = [(c,-s)+v[2:] if i==0 else (s,c)+v[2:] if i==1 else v
                   for i,v in enumerate(basis)]
        for w in [F(1,4),F(1,2),F(3,4)]:
            for length in [F(0),F(1,2),F(1)]:
                delta = check_frame([(v,w,1) for v in basis]+
                                    [(v,1-w,length) for v in rotated])
                assert (delta==0)==(h==0 and length==1)
                count+=1
print("Exact energy, deficit and projection tests on mixed frames:",count)

# Polynomial tangents integrated against exp(-t). Every endpoint exponential
# is bounded by rational powers of the alternating series for exp(-1/4).
exp_lo = sum(F((-1)**k,4**k*factorial(k)) for k in range(20))
exp_hi = exp_lo + F(1,4**20*factorial(20))
ep = I(exp_lo, exp_hi)
powers = [I(1)]
for j in range(48):
    powers.append(powers[-1]*ep)


def tail(i):
    if i == 49:
        return (I(0),)*3
    t=F(i,4)
    return (powers[i], powers[i]*(t+1), powers[i]*(t*t+2*t+2))


def tangent(poly, anchor):
    # Coefficients listed in increasing order.
    result = I(0)
    for i in range(49):
        mid = F(2*i+1, 8)
        f = sum(a*mid**j for j,a in enumerate(anchor))
        v = F(isqrt(f.numerator*10**8//f.denominator),10**4)
        assert v > 0
        integrals = [a-b for a,b in zip(tail(i),tail(i+1))]
        result += (sum(a*b for a,b in zip(poly,integrals))
                   +v*v*integrals[0])*(1/(2*v))
    return result


def radial(J,E,r):
    r = F(r)
    return [J + r/36, -r/18, (E+r/2)/36]


for name,J,E,h0,ub in [
        ("short",F(5,48),F(2),F(3,2),F(4330,10000)),
        ("three-line",F(5,36),F(13,9),F(3,4),F(4503,10000)),
        ("square",F(1,6),F(2),F(6,5),F(5038,10000))]:
    for r in [0,2]:
        y=tangent(radial(J,E,r),radial(J,E,h0))
        y.show(name+" radial tangent at trace square "+str(r))
        assert y.hi < ub
one = I(0)
for i in range(8):
    u = F(2*i+1,16) - F(1,2)
    coefficients = [F(1,12) + u*u + F(1,768) - u/3 + F(1,36),
                    u/3 - F(1,18), F(1,24)]
    one += tangent(coefficients,coefficients)*F(1,8)
one.show("One active cubic axis upper bound")
assert one.hi < F(4500,10000) < F(4503,10000) < bound.lo

# Homogeneous polynomial coefficient check for the three-line frame.
from collections import Counter


def prod_poly(*polys):
    t = {(0,0,0):1}
    for r in polys:
        result = Counter()
        for i,v in t.items():
            for j,u in r.items():
                result[tuple(a+b for a,b in zip(i,j))] += v*u
        t = result
    return t


def lin_poly(*terms):
    out = Counter()
    for c,t in terms:
        for i,v in t.items():
            out[i] += c*v
    return out


x,y,z = [Counter({tuple(int(i==j) for j in range(3)):1}) for i in range(3)]
a,b,c = x+y+z,y+z,z
D = prod_poly(a,b)+prod_poly(b,c)+prod_poly(a,c)
E = sum((prod_poly(l,l,m+n,m+n,m+n) for l,m,n in ((a,b,c),(b,a,c),(c,a,b))), Counter())
signed = lin_poly((1,prod_poly(a,a)),(1,prod_poly(b,b)),(-1,prod_poly(c,c)))
gap = lin_poly((13,prod_poly(a+b,D,D)),(-9,E),(-18,prod_poly(a,b,c,signed)))
assert all(k >= 0 for k in gap.values())
assert gap[(0,0,5)] == 0
print("Positive conorm coefficients in lexicographic descending order:",
      [gap[i] for i in sorted(gap,reverse=True) if gap[i]])
print("Planar separation and the homogeneous energy comparison passed.")

