"""Reproduce the exact examples. Run with Python 3 and SymPy."""
from itertools import product
import sympy as sp

x, y, t = sp.symbols("x y t")


def mean(poly, variables=(x, y)):
    """Exact standard Gaussian product expectation."""
    return sum(coef*sp.prod(sp.factorial2(k-1) for k in index)
               for index, coef in sp.Poly(poly, *variables).terms()
               if all(k % 2 == 0 for k in index))


def check_quartic():
    a, b = x*x-1, y*y-1
    P = (x-y)*a*b
    u, v = sp.diff(P, y)-y*P, x*P-sp.diff(P, x)
    assert sp.expand(sp.diff(u,x)+sp.diff(v,y)-x*u-y*v) == 0
    obj = mean(((a/3-t*u)**2+(b/3-t*v)**2)**2)
    assert obj == (760471104*t**4-3885056*t**3+144128*t**2/9
                   -640*t/27+sp.Rational(128,81))
    val = obj.subs(t, sp.Rational(1,1000))
    assert val < sp.Rational(156944,100000) < obj.subs(t,0)
    print("Fourth-power cost along admissible perturbation:",obj)
    print("Strict upper estimate at t=1/1000:", val, float(val))


def check_energy():
    # Work in standard Gaussian coordinates, differentiating in physical ones.
    cases = 0
    for lam in [(1,), (2,), (1,1), (2,7), (1,3,5)]:
        dim = len(lam)
        z = sp.symbols('z:'+str(dim))
        idx = list(product(range(dim), repeat=3))
        for case in range(4):
            phi, rhs, energy = 0, 0, 0
            for i,j,k in idx:
                # Symmetric tensors including mixed triples and diagonal entries.
                M = [int(i==j==k), 1, (i+j+k)%4-2, int(len({i,j,k})==3)][case]
                H = (z[i]*z[j]*z[k]-int(j==k)*z[i]
                     -int(i==k)*z[j]-int(i==j)*z[k])
                L = sp.prod(lam[h] for h in (i,j,k))
                rate = sum(sp.Rational(1,lam[h]) for h in (i,j,k))
                rhs += H*M/(6*sp.sqrt(L))
                phi += H*M/(6*sp.sqrt(L)*rate)
                energy += M**2/(6*L*rate)
            op = sum((u*sp.diff(phi,u)-sp.diff(phi,u,2))/s for u,s in zip(z,lam))
            assert sp.expand(op-rhs) == 0
            assert sp.simplify(mean(sum(sp.diff(phi,u)**2/s for u,s in zip(z,lam)),z)-energy)==0
            cases += 1
    print("Hermite divergence and anisotropic energy checks:", cases)


def check_cells():
    Q = sp.Rational
    # Triangle parametrized by x*a+y*b with angle pi/3, both squared lengths 1/3.
    m2 = 2*sp.integrate((x*x+x*y+y*y)/3, (y,0,1-x), (x,0,1))
    assert m2==Q(5,36)
    assert sp.integrate(x*x/2, (x,-1,1)) == Q(1,3)
    assert mean(((x*x-1)/6)**2) == Q(1,18)
    print("Voronoi second moments:", m2, Q(1,3))
    for q in range(2,11):
        # Substitute x=1-1/u in the regularly varying tail integral.
        integral = sp.integrate(x**(q-1)*(1-x),(x,0,1))
        assert integral/2 == Q(1,2*q*(q+1))
    print("Radial tail normalization: integer orders 2 to 10 passed")


if __name__ == "__main__":
    print("SymPy",sp.__version__)
    check_quartic()
    check_energy()
    check_cells()
    print("Exact algebra only. The analytic proofs are outside these tests.")
