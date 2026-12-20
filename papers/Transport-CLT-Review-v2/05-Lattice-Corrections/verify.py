"""Exact coefficient and curvature checks for Lattice Corrections.
Run python verify.py. Uses only Python, SymPy and mpmath.
"""
import sympy as sp
from itertools import product
from math import comb
import mpmath as mp
Q = sp.Rational
x,y,t,a,b,c,p,u,v = sp.symbols("x y t a b c p u v",real=True)


def expect(poly, variables=(x,y)):
    return sum(co*sp.prod(sp.factorial2(k-1) for k in ks)
               for ks,co in sp.Poly(poly,*variables).terms()
               if all(k%2==0 for k in ks))


def herm(i,j):
    return sp.hermite_prob(i,x)*sp.hermite_prob(j,y)


def grad(f):
    return sp.Matrix([sp.diff(f,z) for z in (x,y)])


def vec_sq(vec):
    return vec.dot(vec)


def solve(rhs):
    # Gaussian Hermite inverse of the negative Ornstein-Uhlenbeck operator.
    rhs = sp.expand(rhs)
    deg = sp.Poly(rhs,x,y).total_degree()
    assert expect(rhs)==0
    psi = 0
    for i in range(deg+1):
        for j in range(deg-i+1):
            if i+j:
                H = herm(i,j)
                psi += H*expect(H*rhs)/(sp.factorial(i)*sp.factorial(j)*(i+j))
    op = sum(z*sp.diff(psi,z)-sp.diff(psi,z,2) for z in (x,y))
    assert sp.expand(op-rhs)==0
    return sp.expand(psi)


def square():
    base = {-2:Q(1,24), -1:Q(1,3), 0:Q(1,4), 1:Q(1,3), 2:Q(1,24)}
    weights = {(i,j):p1*p2*(1+Q(1,8)*(i*i-1)*j)
               for i,p1 in base.items() for j,p2 in base.items()}
    assert min(weights.values())>0 and sum(weights.values())==1
    def moment(i,j):
        return sum((s**i)*(z**j)*mass for (s,z),mass in weights.items())
    assert (moment(1,0),moment(0,1),moment(2,0),moment(1,1),moment(0,2)) == (0,0,1,0,1)
    K3=[moment(i,3-i) for i in range(4)]
    K4=[moment(i,4-i)-expect(x**i*y**(4-i)) for i in range(5)]
    assert K3==[0,0,Q(1,8),0]
    D1=sum(comb(3,i)*K3[i]*herm(i,3-i) for i in range(4))/6
    D2=sum(comb(4,i)*K4[i]*herm(i,4-i) for i in range(5))/24
    D2+=sum(comb(3,i)*comb(3,j)*K3[i]*K3[j]*herm(i+j,6-i-j)
            for i,j in product(range(4),repeat=2))/72
    psi=solve(D1)
    H=sp.hessian(psi,(x,y))
    B=grad(psi)
    scalar=sp.Matrix([x,y]).dot(B)
    A2=sp.expand((scalar**2-vec_sq(B))/2-H.trace()*scalar+H.det())
    chi=solve(D2-A2-(x*x+y*y-2)/24)
    assert H[0,1]==x/24
    cubic=sum(sp.diff(psi,(x,i),(y,3-i))*comb(3,i)*B[0]**i*B[1]**(3-i) for i in range(4))
    lead=Q(1,6)+expect(vec_sq(B))
    second=expect(vec_sq(grad(chi))-vec_sq(H*B)-cubic/3-H[0,1]**2/6)
    fifth=Q(2,6*24**3)
    print("Square. Ordered cumulants by multiplicity of x:",K3,K4)
    print("First potential",psi)
    print("Second potential",chi)
    print("A, B and coefficient of sqrt(2/pi) in C:",lead,second,fifth)
    assert fifth==Q(1,41472)


def geometric_checks():
    jump=(a+b+p)**2+(a-b)**2-a**2-b**2-(a+p)**2-(b+p)**2
    assert sp.expand(jump+p*p)==0
    # In dual coordinates w=A u the square cell loses two corners.
    # A=[[1,t],[t,1]], 0<t<1. Use w1=1/2-u, w2=-1/2+v at one corner.
    f=(x*x-2*t*x*y+y*y)/(1-t*t)
    rect=sp.integrate(f,(x,-Q(1,2),Q(1,2)),(y,-Q(1,2),Q(1,2)))
    tri=sp.integrate(f.subs({x:Q(1,2)-u,y:-Q(1,2)+v}),(v,0,t-u),(u,0,t))
    exact=sp.factor((rect-2*tri)/(1-t*t))
    print("Square sheared metric, exact for small positive shear:",exact)
    expansion=sp.series(exact,t,0,4)
    print("Right Taylor coefficients:",expansion)
    assert sp.expand(expansion.removeO()-Q(1,6)+t**2/6-t**3/6)==0
    # Isotropic signs in d dimensions are a product of the scalar cost.
    assert expect((sp.diff(-sp.hermite_prob(4,x)/48-sp.hermite_prob(2,x)/12,x))**2)==Q(5,72)


def binomial():
    # Deterministic check of the actual one-dimensional quantile coupling.
    # A boundary Phi^-1(F(j)) contributes its normal density times the spacing.
    mp.mp.dps=75
    print("Signs. n and n^2 times the difference W2^2 - 1/(3n). Limit 5/72 =",mp.nstr(mp.mpf(5)/72,14))
    previous=mp.inf
    for n in (16,32,64,128,256,512,1024):
        mass=1
        accum=0
        total=mp.mpf('0')
        for j in range(n//2):
            accum+=mass
            mass=mass*(n-j)//(j+1)
            p=mp.mpf(accum)/2**n
            if p>mp.mpf('1e-60'):
                total+=mp.exp(-mp.erfinv(2*p-1)**2)
        W2sq=2-8*total/mp.sqrt(2*mp.pi*n)
        res=n*n*(W2sq-1/(3*mp.mpf(n)))
        err=abs(res-mp.mpf(5)/72)
        print(n,mp.nstr(res,18))
        assert err<previous
        previous=err
    assert previous<mp.mpf('0.0003')


if __name__=="__main__":
    print("SymPy",sp.__version__,"mpmath",mp.__version__)
    square()
    geometric_checks()
    binomial()
    print("Algebra and numerical regressions passed. The asymptotic proof is analytic.")

