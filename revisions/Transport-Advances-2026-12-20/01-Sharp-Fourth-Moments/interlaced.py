"""Independent finite tests for Section 11. No simulated data."""
import numpy as np
from scipy.special import ndtri, ndtr, roots_legendre
from scipy.stats import binom
from scipy.integrate import quad
from math import sqrt,pi,cos,exp,log
import sympy as sp

def interlace(k,order):
    n=k**4
    h=(n+(k+.5)**2)**(-.5)
    a=h*(k+.5)
    s=(n*h**4+a**4)**.5
    # Lower half only. The other half has the same cost.
    j=np.arange(max(0,n//2-int(6*sqrt(n))),min(n,n//2+int(6*sqrt(n)))+1)
    prob=binom.pmf(j,n,.5)
    prob=prob/prob.sum()
    xx=np.concatenate(((2*j-n)*h-a,(2*j-n)*h+a))
    mass=np.tile(prob/2,2)
    ix=np.argsort(xx)[:len(j)]
    x=xx[ix]; w=mass[ix]
    p=w.cumsum()
    u,b=roots_legendre(order)
    val=sum(bi*np.dot(w,(x-ndtri(p-w*(1-ui)/2))**2) for bi,ui in zip(b,u))
    # Sum all reciprocal peaks by the partial fractions for csc squared.
    # even centers include 0, whose contribution is below the cutoff.
    def terms(z):
        t=h*z/2
        if abs(t)<.005:
            even=h*h/4*(1/3+t*t/15+2*t**4/189+t**6/675)
        else:
            even=h*h/(4*np.sin(t)**2)-1/z**2
        odd=h*h/(4*np.cos(t)**2)
        return exp(2*n*np.log1p(-2*np.sin(t)**2))*(even*cos(a*z)**2+odd*np.sin(a*z)**2)
    assert .1/s>11
    spectral=2/sqrt(pi)*quad(terms,0,11,epsabs=h**2*1e-14,epsrel=2.e-12)[0]
    return np.array([(val/h**2-1/12)/a**2,(spectral/h**2-1/12)/a**2,(val-spectral)/s**3])

def jump(u,k):
    L=8*sqrt(log(1/u))
    p=u*u/L**4
    mass=np.array([p/2,1-p,p/2])
    shift=np.array([-L,0,L])
    v,w=roots_legendre(k)
    def cost(sd):
        ans=0.
        for left,right in zip((-L-12,-L,-L/2,-L/4),(-L,-L/2,-L/4,0)):
            z=left+(1+v)*(right-left)/2
            y=(z[:,None]-shift)/sd
            cdf=ndtr(y)@mass
            dy=np.exp(-y*y/2)@mass/(sd*sqrt(2*pi))
            ans+=(right-left)*np.dot(w,dy*(z-ndtri(cdf))**2)
        return ans
    mix=cost(1.)
    full=cost(sqrt(1-p*L*L))
    return np.array([mix*L**2/u**2,(full-mix)/u**3])

if __name__=='__main__':
    z=sp.Symbol('z')
    print('Reciprocal peaks and dual lower bound')
    assert sp.limit(1/sp.sin(z)**2-1/z**2,z,0)==sp.Rational(1,3)
    assert sp.integrate(z**2*sp.exp(-z*z)/sp.sqrt(sp.pi),(z,-sp.oo,sp.oo))==sp.Rational(1,2)
    assert sp.simplify(sp.diff(z/2,z)-sp.Rational(1,4))==sp.Rational(1,4)
    print('k   true correction   spectral correction    difference / s^3')
    for k in (14,18,26,38,54,76):
        y=interlace(k,12); x=interlace(k,24)
        assert np.max(abs(x-y))<2e-6
        print(k,*('%.9f'%t for t in x))
    assert abs(x[0]-.25)<.001 and abs(x[1]-.125)<.001
    assert x[2]>.04
    print('u     mixture * L^2/u^2     (full - mixture)/u^3')
    for u in (.02,.005,.001,.0002):
        x=jump(u,256);y=jump(u,384)
        print(u,*('%.10g'%t for t in x))
        assert np.max(abs(x-y))<1e-6 and x[0]>.1
    print('Finite regressions passed. The error estimates require the analytic proof.')
