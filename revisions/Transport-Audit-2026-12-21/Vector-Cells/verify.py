"""Independent finite checks for the vector cell formula.
Run with assertions enabled. No numerical experiment certifies the limit theorem.
"""
from fractions import Fraction as Q
import platform
import math
import numpy as np
import scipy
import sympy as sp
from scipy.special import gammaln,ndtri,ndtr
from scipy.optimize import brentq

if not __debug__:
    raise RuntimeError("Enable assertions")

def gaussian_density(z):
    return math.exp(-z*z/2)/math.sqrt(2*math.pi)

def exact():
    # Rectangular fundamental region and the Hermite inverse.
    sides=[Q(5,2),Q(2)]
    cell=sum(s*s/12 for s in sides)
    smooth=Q(3,2)**2/18
    assert (cell,smooth,cell+smooth)==(Q(41,48),Q(1,8),Q(47,48))
    x=sp.symbols('x',real=True)
    H3=x**3-3*x
    v=sp.diff(H3/12,x)
    assert sp.simplify(x*v-sp.diff(v,x)-H3/4)==0
    assert sp.expand(v**2).coeff(x,4)*3+sp.expand(v**2).coeff(x,2)+v.subs(x,0)**2==sp.Rational(1,8)
    # Product rule for canceling a physical Fourier residual.
    t,k=sp.symbols('t k',nonzero=True,real=True)
    g=sp.exp(-t*t/2)
    a=1+t**2
    wave=sp.exp(-sp.I*k*t)
    flux=-sp.I*g*a*wave/k
    assert sp.simplify(sp.diff(flux,t)+g*a*wave+sp.I*sp.diff(g*a,t)*wave/k)==0
    print("Exact cell, correction, total",cell,smooth,cell+smooth)

def normal_cut(x,w):
    # Gaussian quantile integral by summation by parts.
    left=np.cumsum(w)[:-1]
    right=np.cumsum(w[::-1])[-2::-1]
    z=ndtri(np.minimum(left,right))
    density=np.exp(-z*z/2)/np.sqrt(2*np.pi)
    return float(np.sum(w*x*x,dtype=np.longdouble)+1-2*np.sum(np.diff(x)*density,dtype=np.longdouble))

def corrected_cut(x,w,lam):
    # Exact survival moments of the positive part of g(1+lam H3).
    # Clipping the negative tail instead of a smooth cutoff changes
    # only a superpolynomially small tail in the limit.
    r=brentq(lambda z: 1+lam*(z**3-3*z),-100.,-1.)
    def raw_cdf(z):
        return ndtr(z)-lam*gaussian_density(z)*(z*z-1)
    def raw_sf(z):
        return ndtr(-z)+lam*gaussian_density(z)*(z*z-1)
    base=raw_cdf(r)
    mass=1-base
    def tail_first(z):
        return gaussian_density(z)*(1+lam*z**3)/mass
    mean=tail_first(r)
    second=(ndtr(-r)+gaussian_density(r)*(r+lam*(r**4+r*r+2)))/mass
    left=np.cumsum(w)[:-1]
    right=np.cumsum(w[::-1])[-2::-1]
    terms=[]
    for a,b,dx in zip(left,right,np.diff(x)):
        if min(a,b)<1e-20:
            tail=mean if a<b else 0.
        else:
            if a<b:
                z=brentq(lambda t: (raw_cdf(t)-base)/mass-a,r,16.,xtol=1e-14)
            else:
                z=brentq(lambda t: raw_sf(t)/mass-b,r,16.,xtol=1e-14)
            tail=tail_first(z)
        terms.append(dx*tail)
    cross=x[0]*mean+math.fsum(terms)
    return float(np.sum(w*x*x,dtype=np.longdouble)+second-2*cross)

def binomial(n,p,correct):
    sd=math.sqrt(n*p*(1-p))
    k=np.arange(max(0,int(n*p-8*math.sqrt(n))),min(n,int(n*p+8*math.sqrt(n)))+1)
    x=(k-n*p)/sd
    logw=gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)+k*math.log(p)+(n-k)*math.log(1-p)
    w=np.exp(logw).astype(np.longdouble)
    assert abs(sum(w)-1)<5e-9
    w=w/np.sum(w)
    cost=normal_cut(x,w)
    if correct:
        cost2=corrected_cut(x,w,(1-2*p)/(6*sd))
    else:
        cost2=cost
    return n*np.array([cost,cost2])

def quantiles():
    print("Product quantile calculations, n times squared costs")
    print("      n     Gaussian    corrected      removed   common error")
    for n in (256,1024,4096,16384,65536):
        total=binomial(n,.2,True)+binomial(n,.5,False)
        diff=total[0]-total[1]
        err=max(abs(total[0]-47/48),abs(total[1]-41/48))
        print(f"{n:7d}  {total[0]:.9f}  {total[1]:.9f}  {diff:.9f}   {err:.2e}")
        assert err<.1
    assert err<.0005 and abs(diff-.125)<.0005

def angles():
    # m=3, d=2, with a plane depending on n. Its almost normal first
    # index has tiny w but large y. This tests the cutoff in the proof.
    rng=np.random.default_rng(20261221)
    ell=np.arange(-6,7)
    idx=np.stack(np.meshgrid(ell,ell,ell,indexing='ij'),axis=-1).reshape(-1,3)
    idx=idx[np.any(idx!=0,axis=1)]
    for n in (100,10000,1000000):
        a=n**(-2.)
        G=np.array([[a,0],[math.sqrt(1-a*a),0],[0.,1.]])
        Y=np.array([[math.sqrt(1-a*a)],[-a],[0.]])
        full=2*math.pi*math.sqrt(n)
        w=full*(idx @ G)
        y=full*(idx @ Y)
        nw=np.linalg.norm(w,axis=1)
        ny=np.linalg.norm(y,axis=1)
        assert np.allclose(nw**2+ny**2,full**2*np.sum(idx*idx,axis=1))
        assert np.all(nw[ny<=math.log(n)]>=.95*full)
        at=(idx==[1,0,0]).all(axis=1)
        assert nw[at].item()<.01 and ny[at].item()>math.log(n)
        # Exact Fourier inverse of the negative angular divergence.
        freq=w[ny<=math.log(n)]
        coeff=rng.standard_normal(len(freq))+1j*rng.standard_normal(len(freq))
        v=-1j*freq*coeff[:,None]/np.sum(freq**2,axis=1)[:,None]
        err=np.max(abs(1j*np.sum(freq*v,axis=1)-coeff))
        assert err<1e-12
        print(f"n={n}  excluded length {nw[at].item():.4e}  min retained length {min(nw[ny<=math.log(n)]):.4e}  residual {err:.2e}")

def sharp_reference():
    """Exact endpoint and independent monotone-rearrangement tests for (29a)."""
    from fractions import Fraction as F
    from random import Random
    gen=Random(51929)
    def loss(k,r,b):
        if k<=1:
            return 0
        return (r+b)**2-max(0,r+2*b/k-b)**2
    count=[0,0,0]
    for k in map(F,('0','1/4','1','3/2','2','5/2','5','11')):
        for b in map(F,('0','1/5','1','3','12/5')):
            for r in map(F,('0','1/20','1','2','5')):
                # Upper endpoint for the point masses.
                assert (r-b)**2-r*r-b*b+2*(r*b+k*r*r/2)==k*r*r
                if k<=1:
                    count[0]+=1
                    t=abs(r-b)
                    delta=b*r-k*r*r/2
                else:
                    if r+2*b/k>=b:
                        count[1]+=1
                        x=b/k
                    else:
                        count[2]+=1
                        x=(b-r)/2
                        assert 0<b/x<k
                    t=abs(abs(x-b)-(x+r))
                    delta=-b*r-k*r*r/2
                assert t*t-r*r-b*b+2*delta==-k*r*r-loss(k,r,b)
                for j in range(9):
                    s=k*F(j-4,4)
                    assert (r-b)**2-r*r-b*b+2*(r*b+s*r*r/2)==s*r*r
                    if k>1 and b>0:
                        z=x+(b-x)*F(j,8)
                        assert b/z<=k and 0<=z<=b
                        v=abs(abs(z-b)-(z+r))
                        assert max(0,r+2*b/k-b)<=v<=r+b
                        assert v==2*z+r-b
                        e=v*v-r*r-b*b+2*(-b*r-k*r*r/2)
                        assert -k*r*r-loss(k,r,b)<=e<=-k*r*r
                        if j==0:
                            assert e==-k*r*r-loss(k,r,b)
                        if j==8:
                            assert e==-k*r*r
    assert min(count)>0
    print("Both range constructions passed using nine parameter positions per interval")
    print("Sharp lower endpoint, cases K<=1, positive part active, zero branch:",*count)
    # Choose empirical laws with arbitrary interlacing. For the nonlinear bound
    # isolate the square root of the product R^2 b^2 and compare rationally.
    def nonnegative(c,d,s):
        # c + d sqrt(s) >= 0
        if d>=0:
            return c>=0 or d*d*s>=c*c
        return c>=0 and c*c>=d*d*s
    for _ in range(250):
        k=F(gen.randint(0,20),4)
        g=[F(gen.randint(-20,20),4)]
        val=[F(0)]
        for j in range(12):
            g.append(g[-1]+k*F(gen.randint(-4,4),4))
            val.append(val[-1]+(g[-1]+g[-2])/2)
        n=gen.randint(2,25)
        x,y=(sorted(gen.randrange(13) for _ in range(n)) for _ in range(2))
        z=sorted(i+g[i] for i in x)
        r2=F(sum((i-j)**2 for i,j in zip(x,y)),n)
        t2=sum((i-j)**2 for i,j in zip(z,y))/n
        b2=sum(g[i]**2 for i in x)/n
        delta=sum(val[j]-val[i] for i,j in zip(x,y))/n
        e=t2-r2-b2+2*delta
        assert e<=k*r2
        if k<=1:
            assert -k*r2<=e
        elif k<=2 or r2>=(1-2/k)**2*b2:
            q=4*(k-1)/k
            assert nonnegative(e+k*r2+q*b2/k,q,r2*b2)
        else:
            assert nonnegative(e+(k+1)*r2+b2,2,r2*b2)
    print("Sharp reference inequality checked on 250 empirical pairs by rational arithmetic")

def current_projection():
    # A translated circle carrying its tangent current has zero divergence.
    # Projection onto the unit disk creates a genuine boundary part.
    # Integrate the pullback of a gradient along both arcs, with endpoints
    # at their exact circle intersections, and compare the two contributions.
    from scipy.integrate import quad
    shift=.9
    alpha=math.acos(-shift/2)
    beta=2*math.pi-alpha
    def integrand(t):
        point=np.array([shift+math.cos(t),math.sin(t)])
        vel=np.array([-math.sin(t),math.cos(t)])
        length=np.linalg.norm(point)
        if length>1:
            point=point/length
            vel=(vel-point*np.dot(point,vel))/length
        x,y=point
        grad=np.array([2*x*y+math.cos(x),x*x+3*y**2+1])
        return np.dot(vel,grad),np.linalg.norm(vel)
    inner=quad(lambda u: integrand(u)[0],alpha,beta)[0]
    boundary=quad(lambda u: integrand(u)[0],beta,alpha+2*math.pi)[0]
    variation=quad(lambda u: integrand(u)[1],beta,alpha+2*math.pi)[0]
    assert abs(inner)>1 and abs(inner+boundary)<1e-10
    assert 0<variation<2*alpha
    print(f"Projection of a closed current, interior {inner:.9f}, boundary {boundary:.9f}")
    print(f"Boundary variation {variation:.9f}, exterior variation before projection {2*alpha:.9f}")

if __name__=="__main__":
    print("Python",platform.python_version(),"numpy",np.__version__,"scipy",scipy.__version__,"sympy",sp.__version__)
    exact()
    sharp_reference()
    quantiles()
    angles()
    current_projection()
    print("The quantile integrals use floating point arithmetic and truncated binomial tails.")
