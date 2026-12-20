"""Independent finite calculations for the sharp fourth-moment draft.

Python 3 with numpy, scipy and sympy. These computations check finite identities
and example distributions. No asymptotic statement is inferred by the program.
"""
from itertools import combinations, product
from math import ceil, sqrt, pi, factorial
from importlib.metadata import version
import numpy as np
import sympy as sy
from scipy.special import ndtr, ndtri, roots_legendre
from scipy.stats import binom

Q, M = sy.Rational, sy.Matrix


def dot4law(A, B):
    return [(M([x, y]), p*q) for x, p in A for y, q in B]


def moments(X):
    d = len(X[0][0])
    assert sum(p for x, p in X) == 1
    assert sum((p*x for x, p in X), sy.zeros(d, 1)) == sy.zeros(d, 1)
    C = sum((p*x*x.T for x, p in X), sy.zeros(d))
    P = sum((p*x.dot(x)*x*x.T for x, p in X), sy.zeros(d))
    t = sum((p*x.dot(x)*x for x, p in X), sy.zeros(d, 1))
    H = sum((p*q*x.dot(y)**2*x*y.T for (x,p),(y,q) in product(X, repeat=2)), sy.zeros(d))
    return C, P, t, H


def test_cells():
    A = [(-2, Q(1,5)), (Q(1,2), Q(4,5))]
    B = [(-1, Q(1,2)), (1, Q(1,2))]
    R = M([[3,-4],[4,3]])/5
    X = [(x, p*Q(2,7)) for x,p in dot4law(A,B)]
    X += [(R*x, p*Q(5,7)) for x,p in dot4law(A,A)]
    C, P, t, H = moments(X)
    d, q = 2, 3
    I = sy.eye(d)
    assert C == I
    assert (P-C**2-H).is_positive_semidefinite
    assert H[0,1] and t.dot(t) != 0
    # Uniform projection of the q faces, including the conditional means.
    proj = sy.eye(q)-sy.ones(q)/q
    Hcov = sy.zeros(q)
    for j in range(q):
        e = sy.eye(q)[:,j]
        mu = (e-sy.ones(q,1))/2
        Hcov += proj*((sy.eye(q)-e*e.T)/12+mu*mu.T)*proj/q
    lam = Q(d+3,12*(d+1))
    assert Hcov == lam*proj
    Ucov = sy.zeros(d)
    mass = 0
    counts = [sy.Integer(0)]*len(X)
    for ids in combinations(range(len(X)), q):
        Y = M.hstack(*(X[i][0] for i in ids))
        weight = sy.prod(X[i][1] for i in ids)*sy.det(sy.ones(1,q).col_join(Y))**2
        Ucov += weight*Y*Hcov*Y.T
        mass += weight
        for i in ids:
            counts[i] += weight
    assert mass == 1
    assert counts == [p*(1+x.dot(x)) for x,p in X]
    assert Ucov == lam*(P+I-(P-I-H+t*t.T)/q)
    print("Affine cell, 8 atoms. Exact mass, point marginals, face covariance, full matrix OK")
    print("  affine covariance", Ucov.tolist())
    # General array. Two unequal covariance matrices, with a non-diagonal common rotation.
    factors = [R*sy.diag(3,4)/5, R*sy.diag(4,3)/5]
    Ptot, Atot, Btot = (sy.zeros(d) for _ in range(3))
    Ctot = sy.zeros(d)
    edges = {}
    for F in factors:
        law = [(F*x,p) for x,p in X]
        C, P, t, H = moments(law)
        Ctot += C
        Ptot += P
        Atot += sy.trace(C)*C
        Btot += C**2
        for (x,p),(y,r) in product(law, repeat=2):
            z = tuple(x-y)
            if any(z):
                edges[z] = edges.get(z, 0) + p*r/2
    assert Ctot == I
    # The lengths in the frame density cancel those in the unit determinant.
    Ucov = sy.zeros(d)
    mass = 0
    for (a,wa),(b,wb) in combinations(edges.items(), d):
        D = M.hstack(M(a),M(b))
        weight = wa*wb*D.det()**2
        mass += weight
        Ucov += weight*D*D.T/12
    assert mass == 1
    assert Ucov == (Ptot+Atot+2*Btot)/12
    print("Linear cell, two anisotropic summands. Exact mass and full matrix OK")
    print("  linear covariance", Ucov.tolist())


def test_simplex():
    for d in range(1, 21):
        q = d+1
        proj = sy.eye(q)-sy.ones(q)/q
        Gram = q*proj
        # The tensor squared is the third moment of the inner product of two draws.
        H = sum(x**3 for x in Gram)/q**2
        assert H == d**2-d
        lam = Q(d+3,12*q)
        cost = lam*sy.trace(Gram*proj) / d**2
        assert cost == Q(d+3,12*d)
        assert cost+H/(18*d**2) == Q(5*d+7,36*d)
    print("Regular simplex, dimensions 1 to 20. Exact cubic energy, cell and sum OK")


def phi(x):
    return np.exp(-x*x/2)/np.sqrt(2*np.pi)


def noisy_signs(n, h, nodes):
    """1D optimal coupling from the distribution function, independent of phase formula.

    For unit variance X the maximal product E[XZ] equals integral phi(Phi^-1(F_X(x)))dx.
    Integrate to the median and use symmetry. Work in half-step lattice coordinates.
    """
    assert n%2 == 0
    k = np.arange(max(0, n//2-ceil(6*sqrt(n+h*h))), n//2)
    if h == 0:
        area = phi(ndtri(binom.cdf(k, n, .5))).sum()
    else:
        t, w = roots_legendre(nodes)
        u = (t+1)/2
        r = ceil(6*h)+2
        off = np.arange(-r, r+1)
        p = binom.pmf(k[:,None]+off, n, .5)
        cum = binom.cdf(k-r-1, n, .5)
        F = cum[:,None]+p@ndtr((u[None,:]-off[:,None])*2/h)
        area = (phi(ndtri(F))@(w/2)).sum()
    cost = 2-8*area/sqrt(n+h*h)
    s2 = (n+3*h**4)/(n+h*h)**2
    return cost/s2


def limiting_signs(h):
    if not h:
        return 1/3
    m = np.arange(1, 2+ceil(5/h))
    return 2/pi**2 * (np.exp(-(pi*h*m)**2)/m**2).sum()


def test_noisy():
    print("\nDirect 1D squared transport / s^2 for signs plus Gaussian noise")
    rows = (64, 256, 1024, 4096, 16384)
    print("     h"+ "".join("%12d"%n for n in rows)+"       limit")
    for h in (0., .05, .12, .25, .5, 1., 2.):
        vals = [noisy_signs(n, h, 64) for n in rows]
        th = limiting_signs(h)
        print("%6.2f"%h + "".join("%12.7f"%v for v in vals) + "%12.7f"%th)
        assert max(abs(v-noisy_signs(n,h,96)) for n,v in zip(rows,vals)) < 2e-7
        assert abs(vals[-1]-th) < 1.e-4
        assert min(vals) >= -1e-8
    print("Separate quadratures agree within 2e-7 in normalized squared cost")


def test_rare():
    print("\nOne rare signed summand and n Gaussian summands")
    print("        n   amplitude    fourth share   W2^2/s^2    replacement bound/s^2")
    for n in (10**4, 10**6, 10**8, 10**10):
        M0 = 12.+np.log(n)/2
        p = 1/(sqrt(n)*M0**4)
        sig = sqrt(1-p*M0**2)
        s2 = 3*sig**4/n+p*M0**4
        shift = np.array([-M0,0.,M0])
        mass = np.array([p/2,1-p,p/2])
        def cost(nodes):
            v, w = roots_legendre(nodes)
            ans = 0.
            for left,right in zip((-M0-12,-M0,-M0/2),(-M0,-M0/2,0.)):
                z = left+(1+v)*(right-left)/2
                t = (z[:,None]-shift)/sig
                F = ndtr(t)@mass
                density = phi(t)@mass/sig
                ans += (right-left)*np.dot(w,density*(z-ndtri(F))**2)
            return ans/s2
        x,y = cost(128),cost(192)
        assert abs(x-y) < 1e-9
        upper = ((sig-1)**2+p*M0*M0)/s2
        assert 0 < x <= upper
        print("%10d %11.4f %14.9f %12.8f %18.8f"%(n,M0,p*M0**4/s2,x,upper))


if __name__ == "__main__":
    print(" ".join(k+" "+version(k) for k in ("numpy","scipy","sympy")))
    test_cells()
    test_simplex()
    test_noisy()
    test_rare()
    print("All stated finite checks passed.")
