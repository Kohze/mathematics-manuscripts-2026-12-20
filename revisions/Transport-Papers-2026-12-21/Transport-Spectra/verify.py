"""Rigorous interval checks for the low transport spectra.

Run as python verify.py. Uses python-flint 0.9.0. All decisive comparisons
use Arb balls or exact arithmetic. The paper supplies the reduction to
these finite inequalities, the Ewald formula and the 10^(-24) error bound.
"""
import sys
import flint
from flint import arb as A
from fractions import Fraction as F
from collections import Counter

if not __debug__:
    raise RuntimeError("Please run without -O so all assertions are checked.")
flint.ctx.prec = 140
pi = A.pi()
rtpi = pi.sqrt()
K = pi / A(3).sqrt()
C = 2*pi*A(3).sqrt()
tail = A("0 +/- 1e-24")
unit = A("0 +/- 1")
stats = Counter()


def box(a, b):
    return A(a).union(A(b))


def square(x):
    return (x*x).max(0)


def strbound(x, n=15):
    """For display only."""
    return x.str(n, radius=False)


def polynomial(c, x):
    s = A(0)
    for t in reversed(c):
        s = s*x + t
    return s


def coeffs(p, dual):
    """Apply lambda*d/dlambda to the entire weighted Gaussian term."""
    pp = [p]
    c, d = (A(1)/2, -1) if dual else (A(1), 1)
    for _ in range(2):
        a = pp[-1] + [A(0)]
        pp.append([(c+d*i)*a[i]-d*a[i-1] for i in range(len(a))])
    return pp


P = [coeffs([A(1)], False), coeffs([A(1), A(1), A(1)/2, A(1)/3], False)]
PH = [coeffs([A(1)], True), coeffs([A(5)/2, -A(25)/4, A(3), -A(1)/3], True)]


def exp_deriv(p):
    return [(i+1)*p[i+1]-x for i, x in enumerate(p[:-1])] + [-p[-1]]


dP = [exp_deriv(p[0]) for p in P]
dPH = [exp_deriv(p[0]) for p in PH]


def W(x):
    def f(t):
        return (-t*t).exp() - rtpi*t*t.erfc()
    return f(x.lower()).union(f(x.upper())).max(0)


def invsq(x, b):
    """min(1/x^2,b^2), enclosing derivative on smooth pieces too."""
    if abs(x)*b > 1:
        inv = 1/x
        return inv*inv, -2*inv**3
    if abs(x)*b < 1:
        return A(b*b), A(0)
    return A(0).union(b*b), unit*(2*b**3)


class Chart:
    """One Ewald geometry. Retain the origin separately on the dual side."""
    def __init__(self, a, u, v, lo, hi, grad=False):
        stats["charts"] += 1
        self.lo, self.hi = A(lo), A(hi)
        self.direct, self.dual = [], []
        D = a+u+v
        assert a in (1, 2) and u > A(".36") and v > A(".36")
        assert u < A(".74") and v < A(".74")
        assert self.lo > A(".6") and self.hi < 12
        self.grad = grad
        for n in range(25):
            for j in range(1 if n == 0 else -24, 25):
                y = j-v*n
                x = n+y/D
                yy, xx = square(y), square(x)
                A1, A2 = 3*xx, pi*pi*xx
                if not A1+self.lo*yy > 175:
                    b, db = invsq(x, 16*max(1, n))
                    fac = 2*(-A1).exp()
                    term = (yy, fac*b, A1)
                    if grad:
                        term += (fac*(db-6*x*b), 2*y, -y/(D*D), -x/D, -n)
                    self.direct.append(term)
                if not A2/self.hi+K*K*yy > 175:
                    z = K*abs(y)
                    term = (A2, 2*W(z), K*K*yy)
                    if grad:
                        sign = 1 if y > 0 else -1 if y < 0 else unit
                        erfc = z.lower().erfc().union(z.upper().erfc())
                        term += (2*pi*pi*x, -2*rtpi*K*erfc*sign, -y/(D*D), -x/D, -n)
                    self.dual.append(term)

    def evaluate(self, k, t, order=0, grad=False):
        assert self.lo <= t.lower() and self.hi >= t.upper()
        assert not grad or (order == 0 and self.grad)
        stats["energy"] += 1
        inv = 1/t
        pre = C*t.sqrt()
        s = -3*t + pre*PH[k][order][0]
        u = v = A(0)
        for row in self.direct:
            B, c, base = row[:3]
            z = t*B
            if base+z > 175:
                continue
            e = t*(-z).exp()
            Q = e*polynomial(P[k][order], z)
            s += c*Q
            if grad:
                dc, dy, xu, xv, yv = row[3:]
                fx = Q*dc
                fy = e*c*polynomial(dP[k], z)*t*dy
                u += fx*xu
                v += fx*xv+fy*yv
        for row in self.dual:
            B, c, base = row[:3]
            h = B*inv
            if base+h > 175:
                continue
            e = pre*(-h).exp()
            Q = e*polynomial(PH[k][order], h)
            s += c*Q
            if grad:
                dx, dc, xu, xv, yv = row[3:]
                fx = e*c*polynomial(dPH[k], h)*inv*dx
                fy = Q*dc
                u += fx*xu
                v += fx*xv+fy*yv
        if grad:
            return s+tail, u+tail, v+tail
        return s+tail


def row_test():
    """A rational lower bound at D >= 7/2. Includes both signs."""
    N, m = 128, 256
    for k, t, row_lb, goal in [(0, F(13,10), F(16,5), F(1387,100)),
                               (1, F(7,2), F(12), 82)]:
        def q(zmin, zmax):
            lower = 1+zmin+zmin**2/2+zmin**3/3 if k else 1
            assert 0 <= zmin <= zmax <= m
            return lower*(1-zmax/m)**m
        for i in range(-N//2, N//2):
            s = 0
            for j in (-1, 0, 1):
                a, b = F(j*N+i, N), F(j*N+i+1, N)
                assert a*b >= 0
                low = t*min(a*a, b*b)
                high = t*max(a*a, b*b)
                s += 2*t*q(low, high)/(1+max(b, F(0))*F(2,7))**2
            assert s > row_lb, (i, float(s))
        assert 2*t*F(7,2)**2*q(t,t)+F(41,25)*row_lb > goal
    print("D >= 7/2. Exact row estimates passed.")


def at(k, x, y, t):
    u, v = (y, x) if k else (x, y)
    c = Chart(2, A(u), A(v), t-A(".01"), t+A(".01"), True)
    e, du, dv = c.evaluate(k, t, grad=True)
    return (e, dv, du) if k else (e, du, dv)


def split2d(f, a, b, c, d, depth=0):
    if f(a.union(b), c.union(d)):
        return
    assert depth < 22, (a,b,c,d)
    if b-a > d-c:
        h = (a+b)/2
        split2d(f, a, h, c, d, depth+1)
        split2d(f, h, b, c, d, depth+1)
    else:
        h = (c+d)/2
        split2d(f, a, b, c, h, depth+1)
        split2d(f, a, b, h, d, depth+1)


def barriers():
    for k, phase, barrier in [(0, "1.49", "13.8362"), (1, "3.78", "77.3211")]:
        t = A(phase)
        # Input here is physical u,v.
        def exclude(a, b, c, d):
            def passed(u, v):
                x, y = (v, u) if k else (u, v)
                e, ex, ey = at(k, x, y, t)
                if e > A(barrier):
                    return True
                if ex > 0 and ey > 0:
                    return at(k, x.lower(), y.lower(), t)[0] > A(barrier)
                return False
            split2d(passed, *map(A, (a,b,c,d)))
        exclude(".577", ".733", ".577", ".733")
        exclude(".702", ".733", ".366", ".733")
        if k:
            exclude(".3795", ".423", ".613", ".635")
        else:
            exclude(".408", ".423", ".613", ".635")
            exclude(".613", ".635", ".408", ".423")
            exclude(".61790", ".619", ".38196", ".387")
            exclude(".61338", ".61343", ".38655", ".387")
            exclude(".61735", ".61737", ".38263", ".387")
            # A sloping lower boundary in the odd-run test.
            assert at(k, ".61803", ".38194", t)[0] > A(barrier)
            _, du, dv = at(k, box(".61803",".631"), box(".3795",".387"), t)
            assert du > 3 and dv > 0 and dv < 5
    print("Finite digit exclusions passed.")


def slopes():
    for k, phase in [(0,box("1.487128","1.487129")),
                     (1,box("3.780266","3.780268"))]:
        # x and y have the order adapted to each orientation.
        _, dx, dy = at(k, box(".5856",".58661"), box(".41339",".41901"), phase)
        assert dx > 0 and dy > 0 and dx < 2*dy
        def tight(x, y):
            _, dx, dy = at(k, x, y, phase)
            return dy > 0 and dx > A("1.005")*dy
        split2d(tight, *map(A, (".58578",".58661",".41339",".41422")))
        start, end = ("1.45","1.52") if not k else ("3.73","3.83")
        def test(t1,t2,depth=0):
            t = t1.union(t2)
            x, y = box(".58578",".58579"), box(".41418",".41422")
            u, v = (y,x) if k else (x,y)
            chart = Chart(2,u,v,t1-A(".01"),t2+A(".01"),True)
            _, du, dv = chart.evaluate(k,t,grad=True)
            second = chart.evaluate(k, t, 2)
            if second < 0 and min(du.lower(),dv.lower()) > [2,10][k] and max(du.upper(),dv.upper()) < [6,60][k]:
                return
            assert depth < 12
            mid=(t1+t2)/2
            test(t1,mid,depth+1)
            test(mid,t2,depth+1)
        test(A(start),A(end))
    print("Strict comparison of the two one-sided sensitivities passed.")


G = (A(5).sqrt()-1)/2
R = A(2).sqrt()-1
L = 1-R
J = [("1.45","1.52"),("3.73","3.83")]
start = [A(".7"), A("1.62")]


def coords(s, i):
    def cf(sign):
        z = box(".36",".74")
        for j in range(120,0,-1):
            z = 1/(int(s[(i+sign*j) % len(s)])+z)
        return z
    return int(s[i]), cf(-1), cf(1)


def mkchart(a,u,v):
    return Chart(a,u,v,A(".65"),A("11.9"))


def global_upper(ch,k,a,b,z,depth=0):
    """Cover [a,b]. Taylor's formula uses the log of the phase."""
    stats["cells"] += 1
    t = a.union(b)
    if ch.evaluate(k,t) < z:
        return
    m = (a+b)/2
    ell = (t/m).log()
    fm = ch.evaluate(k,m)
    d = ch.evaluate(k, t, 1)
    if d > 0 and ch.evaluate(k, b) < z:
        return
    if d < 0 and ch.evaluate(k, a) < z:
        return
    if fm+d*ell < z:
        return
    dm, dd = ch.evaluate(k,m,1), ch.evaluate(k,t,2)
    if fm+dm*ell+square(ell)*dd/2 < z:
        return
    assert depth < 22, (a,b,fm,z)
    global_upper(ch,k,a,m,z,depth+1)
    global_upper(ch,k,m,b,z,depth+1)


def concave(ch,k,a,b,depth=0):
    if ch.evaluate(k,a.union(b),2) < 0:
        return
    assert depth < 18, (a,b)
    m = (a+b)/2
    concave(ch,k,a,m,depth+1)
    concave(ch,k,m,b,depth+1)


def isolate(ch,k,guess):
    # Newton iterations only propose a bracket.
    m = A(guess)
    for _ in range(4):
        m = (m-m*ch.evaluate(k,m,1)/ch.evaluate(k,m,2)).mid()
    a, b = m-A("1e-16"), m+A("1e-16")
    assert ch.evaluate(k,a,1) > 0 and ch.evaluate(k,b,1) < 0
    phase = a.union(b)
    peak = ch.evaluate(k,m) + ch.evaluate(k,phase,1)*(phase/m).log()
    assert peak.rad() < A("2e-22")
    return phase, peak


def cycle(k,s,i,guess):
    if s == "limit":
        u,v = (R,L) if k else (L,R)
        A0 = (2,u,v)
        indices = [i]
    else:
        A0 = coords(s,i)
        indices = range(len(s))
    ch = mkchart(*A0)
    phase, peak = isolate(ch,k,guess)
    for j in indices:
        a,u,v = coords(s,j) if s != "limit" else A0
        top = (start[k]/(v*v)).upper()
        if j != i:
            global_upper(mkchart(a,u,v), k, start[k], top, peak.lower())
        else:
            lo,hi = ((phase-A(".025")).lower(),(phase+A(".025")).upper())
            assert start[k] < lo and hi < top
            concave(ch,k,lo,hi)
            global_upper(ch,k,start[k],lo,peak.lower())
            global_upper(ch,k,hi,top,peak.lower())
    return phase,peak


def uniform(k):
    # All even runs of twos of length >= 6 and the isolated pair at infinity.
    X, Y = box(".5857864",".5857872"), box(".4141893",".4142136")
    T, S = box(".4142135",".4142178"), box(".7071046",".7071069")
    Z = box(".3866",".41901")
    low = [A("13.8360"), A("77.3202")][k]
    for j,(a,u,v) in enumerate([(2,X,Y), (2,Y,X), (1,T,S), (1,S,T), (2,Z,Z)]):
        top = (start[k]/(v*v)).upper()
        ch = mkchart(a,u,v)
        if j == k:
            lo,hi = map(A,J[k])
            test = [A("1.4871281"),A("3.780267")][k]
            assert start[k] < lo and hi < top
            assert ch.evaluate(k, test) > low
            global_upper(ch,k,start[k],lo,low)
            global_upper(ch,k,hi,top,low)
        else:
            global_upper(ch,k,start[k],top,low)


def edge_constants(k, phase):
    _, dx, dy = at(k,L,R,phase)
    rho = R**2
    q = dx/dy*rho**2
    scale = dy*(R+1/R)*(L-R)/(L+1/R)
    assert q > rho**2 and q < A(".039")
    assert rho+q < A(".21")
    assert (q-rho**2)/rho**(2 if k else 4) > A(".24")
    if k == 0:
        assert q/rho**2-1 < A(".008")
    ph = [box("1.487128","1.487129"),box("3.780266","3.780268")][k]
    assert ph.contains(phase)
    print("  derivatives", dx, dy)
    print("  edge penalty and scale", q, scale)


def digit_checks():
    def iterate(a, n, z):
        for j in range(n):
            z = 1/(a+z)
        return z

    def bounds(a, n, lo, hi):
        x = iterate(a, n, A(lo))
        y = iterate(a, n, A(hi))
        return x.union(y)

    def inside(t, lo, hi):
        assert A(lo) < t and t < A(hi), t

    inside((A(3).sqrt()-1)/2, ".366", ".367")
    inside(A(3).sqrt()-1, ".732", ".733")
    inside(bounds(1,1,".366",".733"), ".577", ".733")
    inside(bounds(2,1,".366",".733"), ".365", ".423")
    assert 1/(2+(A(3).sqrt()-1)) > A(".366")
    assert 1/(1+A(".423")) > A(".702")
    assert 1/(2+A(".423")) > A(".408")
    inside(bounds(1,2,".408",".423"), ".5847", ".5873")
    for n in (3,4):
        inside(bounds(1,n,".408",".423"), ".613", ".635")
    assert 1/(2+A(".635")) > A(".3795")
    s = bounds(2,2,".577",".635")
    assert iterate(1,2,s) < A(".58690")
    assert iterate(1,3,s.lower())-iterate(1,3,s.upper()) < A(".00011")
    assert iterate(1,3,s) < A(".631")
    assert 1/(2+A(".61814")) > A(".38194")
    assert 1/(2+A(".61814"))**2 < A(".15")
    inside(iterate(1,4,s), ".61338", ".61343")
    inside(iterate(1,6,s), ".61735", ".61737")
    inside(iterate(1,8,s), ".61790", ".619")
    assert 1/(2+G) > A(".38196")
    assert 1/(2+A(".58690")) > A(".38655")
    assert 1/(2+A(".61343")) > A(".38263")
    assert 1/(2+A(".5847")) < A(".387")
    for n in (3,4):
        inside(1-bounds(2,n,".5847",".5873"), ".5856", ".58661")
    for n in (2,3):
        inside(bounds(2,n,".5856",".58661"), ".41339", ".41901")
    inside(bounds(2,1,".5856",".58661"), ".3866", ".387")
    assert (A(".58661")-R)/(A(".5856")-R) < A("1.006")
    assert (A(".58661")-R)/(L-R) < A("1.005")
    assert (A(".18")**2)*A("1.006") < A(1)/25
    assert A(".423")*R < A(".18")
    inside(1-bounds(2,7,".5856",".58661"),".5857864",".5857872")
    inside(bounds(2,5,".5856",".58661"),".4141893",".4142136")
    s = bounds(2,6,".5856",".58661")
    inside(s,".4142135",".4142178")
    inside(1/(1+s),".7071046",".7071069")
    print("Continued fraction endpoint checks passed.")


def main():
    print("Transport spectra. Rigorous enclosures with python-flint",flint.__version__)
    print("Arb precision",flint.ctx.prec,"bits")
    row_test()
    digit_checks()
    barriers()
    slopes()
    for k in (0,1):
        m = {}
        print("Profile", k, "  columns = period, phase, raw peak, normalized peak")
        for s,i,g in [
            ("1",0,("1.03","1.8")), ("2",0,("1.56","3.57")),
            ("2211",k,("1.5","3.79")),
            ("221111",k,("1.49","3.81")),
            ("22111111",k,("1.49","3.81")),
            ("222211",3*k,("1.49","3.78")),
            ("22222211",5*k,("1.49","3.78")),
            ("limit",0,("1.49","3.78"))
        ]:
            phase,pk = cycle(k,s,i,g[k])
            m[s] = pk
            print(s,phase,pk,pk/((5 if k else 1)*pi**4))
            if s == "limit":
                edge_constants(k,phase)
        assert m["1"] < m["2"] < m["2211"] < m["222211"]
        assert m["222211"] < m["22222211"] < m["limit"]
        if k:
            assert m["limit"] < A("77.3211") < m["221111"] < m["22111111"]
        else:
            assert m["2211"] < m["221111"] < m["222211"]
            assert m["222211"] < m["22111111"] < m["22222211"]
            assert m["limit"] < A("13.8362")
        uniform(k)
        print("Global phase checks passed for profile",k)
    print("All checks passed.")
    print("Evaluations",dict(stats))


if __name__ == "__main__":
    main()
