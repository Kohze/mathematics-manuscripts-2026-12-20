"""Independent finite diagnostics for Ordered Gaussian costs.

The proof of separation uses the rational checks. The two quadratures
illustrate the optimum and the small multiplier analysis.
"""
from fractions import Fraction as Q
import platform
import math
import numpy as np
import scipy
import sympy as sp
from scipy.special import roots_hermitenorm, beta, gamma
from scipy.integrate import quad
from scipy.optimize import brentq

if not __debug__:
    raise RuntimeError("Enable assertions")

def exact_bounds():
    x,z=sp.symbols('x z')
    assert sp.expand((x+z)**4 - x**4 -4*x**3*z -2*x**2*z**2 -z**2*(2*x+z)**2)==0
    a=Q(1,6)
    d3,d5=Q(173205,100000),Q(223606,100000)
    assert 0<d3**2<3 and 0<d5**2<5
    upper=3+4*a/(3*d3)+12*a*a/d5
    lower=3+2*a-a*a
    assert upper<Q(3278,1000)<Q(3305,1000)<lower
    print("Exact rational upper and lower bounds",upper,lower)
    print("Certified gap at least",lower-upper)

def fourth(a,b,n):
    # Evaluate the multiplier formula with discrete Gaussian weights.
    y,w=roots_hermitenorm(n)
    y,w=y[n//2:],w[n//2:]*math.sqrt(2/math.pi)
    assert min(y)>0 and abs(sum(w)-1)<1e-12
    yy=b*y*y
    def u(lam):
        # Positive root of u^3+yy*u=lam in a cancellation-free form.
        r=np.sqrt(yy/3)
        return 2*r*np.sinh(np.arcsinh(lam/(2*r**3))/3)
    total=0.
    err=0.
    for x,weight in zip(math.sqrt(a)*y,w):
        lam=brentq(lambda t: float(w @ u(t))-x,0.,max(1.,8*x**3+8*x*b),xtol=1e-15)
        sol=u(lam)
        err=max(err,abs(float(w @ sol)-x))
        assert np.max(np.abs(sol*(sol**2+yy)-lam))<1e-8*(1+lam)
        total+=weight*float(w @ ((sol**2+yy)**2))
    assert err<1e-10
    return total,err

def inverse_scaling(p,r):
    # Evaluate the mean in log t coordinates with y=r*t.
    c=math.sqrt(2/math.pi)
    def f(t):
        # log of the solution of f*(f*f+t*t)^((p-2)/2)=1.
        return math.exp(brentq(lambda z: z+(p-2)/2*np.logaddexp(2*z,2*t),-1000.,1000.))
    def fun(t):
        return f(t)*math.exp(t-.5*(r*math.exp(t))**2)
    I=quad(fun,-65,0,epsabs=1e-11,epsrel=1e-11)[0]
    I+=quad(fun,0,math.log(14/r),epsabs=1e-11,epsrel=1e-11)[0]
    x=c*r*r*I
    if p>3:
        coeff=c*(p-2)/(2*(p-1))*beta((p-3)/(2*(p-1)),1.5)
        approx=coeff*r*r
    elif p==3:
        approx=c*r*r*math.log(1/r)
    else:
        approx=2**((2-p)/2)*gamma((3-p)/2)/math.sqrt(math.pi)*r**(p-1)
    return x/approx

def main():
    print("Python",platform.python_version(),"numpy",np.__version__,"scipy",scipy.__version__,"sympy",sp.__version__)
    exact_bounds()
    for n in (48,128,384,1024):
        A,ea=fourth(1/6,1,n)
        B,eb=fourth(1,1/6,n)
        print(f"Order {n:4d}  first small {A:.9f}  last small {B:.9f}  max mean residual {max(ea,eb):.2e}")
        assert A<3.278<3.305<B
    print("Ratio of mean to leading expression in Sections 13-14")
    for p in (1.5,2,2.5,3,4,6):
        vals=[inverse_scaling(p,r) for r in (1e-2,1e-6,1e-12,1e-20)]
        print(f"p={p:3.1f}",*(f"{x:.8f}" for x in vals))
        assert abs(vals[-1]-1)<(0.03 if p==3 else 1e-6)
    print("Only the polynomial and rational checks certify the strict bounds.")

if __name__=="__main__":
    main()
