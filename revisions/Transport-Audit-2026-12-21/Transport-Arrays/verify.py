"""Reproduce the algebra and direct transport checks in the review package.
Run with assertions enabled. No manuscript modules or asymptotic Fourier series
are used in the quadrature. Python, numpy, scipy and sympy are required.
"""
import platform
import numpy as np
import scipy
import sympy as sp
from scipy.special import ndtr, ndtri, roots_legendre

if not __debug__:
    raise RuntimeError("Enable assertions")

def gaussian_integral(p, *variables):
    total = 0
    for powers, coeff in sp.Poly(p, *variables).terms():
        if all(j % 2 == 0 for j in powers):
            total += coeff * sp.prod(sp.factorial2(j-1) for j in powers)
    return sp.expand(total)

def algebra():
    x,y,t = sp.symbols("x y t")
    a,b = x*x-1,y*y-1
    P = (x-y)*a*b
    u,v = sp.diff(P,y)-y*P,x*P-sp.diff(P,x)
    assert sp.expand(sp.diff(u,x)+sp.diff(v,y)-x*u-y*v)==0
    value = gaussian_integral(((a/3-t*u)**2+(b/3-t*v)**2)**2,x,y)
    assert value == (sp.Rational(128,81)-640*t/27+144128*t**2/9
                     -3885056*t**3+760471104*t**4)
    improved = value.subs(t,sp.Rational(1,1000))
    assert improved < sp.Rational(156944,100000) < value.subs(t,0)
    print("Gamma coupling upper bound (exact)",improved,float(improved))
    H3=x**3-3*x
    assert gaussian_integral((t*a/3+H3/4)**2,x)==2*t**2/9+sp.Rational(3,8)
    assert gaussian_integral((H3/12)**2,x)==sp.Rational(1,24)
    print("Mixed Hermite energy and smoothing energy verified")
    for M in range(6,122,2):
        for j in range(2,M//2):
            for l in range(j):
                z=sp.Rational(M-2*j+l,M-2)
                assert 0<=z<1 and j-sp.Rational(l,2)-z == M*(1-z)/2
    print("Lemma 3 exponent identity checked for even orders 6 through 120")

def sparse():
    # Normalized jump probability and cost scale from Appendix A.
    for j in range(1,6):
        u=4**(4**(j-1))
        n=u*u
        p=sp.Rational(1,(j+1)**2*u**16)
        assert n*p < sp.Rational(1,8)
        assert u**12*n*p*n**2 == sp.Rational(n,(j+1)**2)
        assert 4*2*100 < u**6
        assert 16*4**(j-1) < u**6
    print("Appendix A: first five sparse jump scales verified")

def direct(n, offset, points, cutoff):
    # Integrate over positive x in raw (unnormalized) units, by symmetry.
    # Given j positive excess signs, raw locations are 2j, j=-n/2,...,n/2.
    assert n%2==0
    v=np.log(n)/np.pi**2+offset
    assert v>0
    width=np.sqrt(v)
    scale=np.sqrt(n+v)
    half=n//2
    j=np.arange(1,half+1,dtype=np.longdouble)
    positive=np.cumprod((half-j+1)/(half+j))
    mass=np.concatenate((positive[::-1],[np.longdouble(1)],positive))
    mass/=mass.sum()
    suffix=np.concatenate((np.cumsum(mass[::-1])[::-1],[0.])).astype(float)
    mass=mass.astype(float)
    nodes,weights=roots_legendre(points)
    cells=np.arange(int(np.ceil(cutoff*scale/2)))
    # Ignore Gaussian tails beyond at least 16 standard deviations at
    # individual sites, retaining the entire mass of sites to the right.
    window=int(np.ceil(8*width))+1
    assert cells[-1]+window+1<half
    x=(2*cells[:,None]+1+nodes).reshape(-1)
    i=np.repeat(cells,points)
    jj=i[:,None]+np.arange(-window,window+1)
    z=(x[:,None]-2*jj)/width
    m=mass[half+jj]
    sf=suffix[half+i+window+1]+(m*ndtr(-z)).sum(axis=1)
    density=(m*np.exp(-z*z/2)).sum(axis=1)/(width*np.sqrt(2*np.pi))
    assert np.all((sf>0)&(sf<1))
    w=2*np.tile(weights,len(cells))*density
    assert abs(w.sum()-1)<2e-10
    displacement=n*(x/scale+ndtri(sf))
    return np.dot(w,displacement**2)

def smoothing():
    print("\nCritical smoothing: direct n^2 W2^2, continuous Gaussian mixture")
    print("offset       n      direct         limit        difference   quadrature change")
    for b in (-0.12,0.,0.22):
        limit=1/24+2*np.exp(-np.pi**2*b)/np.pi**2
        errs=[]
        for n in (256,1024,4096,16384,65536):
            first=direct(n,b,12,9)
            second=direct(n,b,20,10)
            delta=abs(first-second)
            print(f"{b:6.2f} {n:7d}  {second:12.9f}  {limit:12.9f}  {second-limit:12.3g}  {delta:10.3g}")
            assert delta<2e-8
            errs.append(abs(second-limit))
        assert errs[-1]<errs[0]/10 and errs[-1]<0.001
    print("Quadrature comparisons are numerical checks, not interval bounds.")

if __name__=="__main__":
    print("Python",platform.python_version(),"numpy",np.__version__,"scipy",scipy.__version__,"sympy",sp.__version__)
    algebra()
    sparse()
    smoothing()

