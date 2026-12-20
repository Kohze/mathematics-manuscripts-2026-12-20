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
