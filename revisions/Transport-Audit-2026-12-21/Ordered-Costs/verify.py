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
    x,y,w,r,s=sp.symbols('x y w r s')
    diff = (r*w**4+2*s*w*w*y*y-r*x**4-2*s*x*x*y*y
            + 4*s*s*(y*y-1)**2/(3*r)-(4*r*x**3+4*s*x)*(w-x))
    rem = (r*(w-x)**2*(w**2+2*x*w)+2*s*(w-x)**2*y*y
           +(3*r*x*(w-x)+2*s*(y*y-1))**2/(3*r))
    assert sp.cancel(diff-rem)==0
    def normal(expr):
        return sum(c*sp.factorial2(k-1) for (k,),c in sp.Poly(expr,y).terms() if k%2==0)
    poly=(11-y*y)/10
    assert normal(poly)==1 and 3*normal(poly**4)==sp.Rational(1641,500)
    assert normal(poly**2*y*y)==sp.Rational(7,10)
    assert 2*Q(3,10)-Q(141,500)==Q(159,500)
    assert 2-Q(18,128)-Q(4,27)>Q(171,100)
    assert Q(171,100)-2+Q(159,500)>Q(1,40)
    print("Square completion, trial moments and the two gap branches passed")
    a,h=Q(1,6),Q(4,5)
    d2,d4=Q(16124,10000),Q(20493,10000)
    assert 0<d2**2<1+2*h and 0<d4**2<1+4*h
    upper=3+2*a*(1+h)/d2**3+3*a*a*(1+h)**2/d4
    lower=3+2*a+a*a/3
    assert upper<Q(3275,1000)<Q(3342,1000)<lower==Q(361,108)
    print("Exact rational upper and lower bounds",upper,lower)
    print("Certified gap at least",lower-upper)

def first(a,b):
    m=math.sqrt(2/math.pi)
    return quad(lambda x: m*math.exp(-x*x/2)*math.sqrt(a*x*x+b*m*m),0,math.inf,
                epsabs=1e-12,epsrel=1e-12)[0]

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
        assert A<3.275<3.342<B
    for a in (1e-4,1/6,0.5,0.9,0.999):
        gap=first(1,a)-first(a,1)
        assert gap>0
        print(f"p=1  variance ratio {a:.8f}  gap {gap:.10f}")
    print("Ratio of mean to leading expression in Sections 13-14")
    for p in (1.5,2,2.5,3,4,6):
        vals=[inverse_scaling(p,r) for r in (1e-2,1e-6,1e-12,1e-20)]
        print(f"p={p:3.1f}",*(f"{x:.8f}" for x in vals))
        assert abs(vals[-1]-1)<(0.03 if p==3 else 1e-6)
    print("Only the polynomial and rational checks certify the strict bounds.")

if __name__=="__main__":
    main()
