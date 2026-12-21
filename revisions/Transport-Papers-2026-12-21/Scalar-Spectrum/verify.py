"""Checks for Exact scalar transport and the distribution of central limit errors.
No sampled paths are used as evidence for metric genericity.
"""
import platform
import math
import numpy as np
import scipy
import sympy as sp
from scipy.special import gammaln,ndtri,ndtr,eval_hermitenorm
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("Enable assertions")

def exact():
    tau=(1+sp.sqrt(5))/2
    p2=2*tau/27
    p1=sp.Rational(2,3)-tau*p2
    p0=1-p1-p2
    mu=sp.Rational(2,3)
    v=[0,1,tau]
    p=[p0,p1,p2]
    assert all(t>0 for t in p)
    cm=lambda j:sp.simplify(sum(w*(z-mu)**j for w,z in zip(p,v)))
    assert cm(1)==0 and cm(3)==0
    var=cm(2)
    k4=sp.simplify(cm(4)/var**2-3)
    K=sp.Matrix([[0,1],[1,1]])
    C=sp.Matrix([[-(1-tau),1],[-tau,1]])
    assert sp.simplify(C*K**(-2)-sp.diag(tau**(-2),tau**2)*C)==sp.zeros(2)
    assert sp.simplify(C.det()-sp.sqrt(5))==0
    assert sp.simplify(C*K.inv()-sp.diag(1/tau,-tau)*C)==sp.zeros(2)
    assert sp.simplify(var-(6+2*tau)/27)==0
    assert sp.simplify(cm(4)-(2+8*tau)/81)==0
    i,j=sp.symbols('i j')
    h=C*sp.Matrix([i,j])
    assert sp.simplify(h[0]*h[1]-(j**2-i*j-i**2))==0
    print("Three-point variance and fourth cumulant",var,k4)
    return np.array([float(w) for w in p]),float(tau),float(sp.sqrt(var)),float(k4)

def quantile2(x,w):
    # Evaluate E X^2+1-2 E(X Z) from the Gaussian density at the cut points.
    order=np.argsort(x)
    x,w=x[order],w[order]
    w=np.longdouble(w)/np.sum(w,dtype=np.longdouble)
    tail=np.minimum(np.cumsum(w)[:-1],np.cumsum(w[::-1])[-2::-1])
    z=ndtri(np.array(tail,dtype=float))
    g=np.exp(-z*z/2)/np.sqrt(2*np.pi)
    cov=np.sum(g*np.diff(x),dtype=np.longdouble)
    return float(np.sum(w*x*x,dtype=np.longdouble)+1-2*cov)

def direct(n,p,tau,sigma):
    def band(prob):
        return np.arange(max(0,int(n*prob-8*math.sqrt(n))),min(n,int(n*prob+8*math.sqrt(n)))+1)
    i,j=np.meshgrid(band(p[1]),band(p[2]),indexing="ij")
    k=n-i-j
    i,j,k=(v[k>=0] for v in (i,j,k))
    logmass=gammaln(n+1)-gammaln(k+1)-gammaln(i+1)-gammaln(j+1)
    logmass+=k*math.log(p[0])+i*math.log(p[1])+j*math.log(p[2])
    w=np.exp(logmass)
    assert abs(sum(w)-1)<1e-9
    x=(i+tau*j-n*(2/3))/(sigma*math.sqrt(n))
    return n*math.sqrt(quantile2(x,w))

def data(p,tau,sigma,k4):
    Q=np.diag(p[1:])-np.outer(p[1:],p[1:])
    delta=(2*np.pi)**2*math.sqrt(np.prod(p))
    bottom=(2*np.pi*math.sqrt(np.prod(p))/sigma)*np.array([-tau,1.])
    top=(2*np.pi/(delta*sigma))*np.array([1.,tau]) @ Q
    raw=np.vstack((top,bottom))
    reduced=np.vstack((np.array([tau-1,1.])/(math.sqrt(5)*bottom[1]),bottom))
    assert abs(np.linalg.det(raw)-1)+abs(np.linalg.det(reduced)-1)<1e-12
    assert abs((raw @ np.linalg.inv(reduced))[1,0])<1e-14
    return raw,reduced,delta,delta**2*k4**2/96

def energy(M,tau,n,maxx=20000.,height=9.):
    # The second row is proportional to (-tau,1).  At these times the
    # height cutoff admits only the nearest j for a fixed first index i.
    alpha=math.sqrt(n)
    assert M[1,1]*alpha>2*height
    end=int(math.ceil(M[1,1]*alpha*maxx+abs(M[0,1])*height/alpha))
    i=np.arange(1,end+1)
    j=np.rint(tau*i)
    y=(j-tau*i)*M[1,1]*alpha
    x=(M[0,0]*i+M[0,1]*j)/alpha
    keep=(abs(x)<=maxx)&(abs(y)<=height)
    return 2*float(np.sum(np.exp(-y[keep]**2)/x[keep]**2))

def asymmetric_binomial():
    # The leading W1 is the L1 norm of the sum of an independent
    # uniform and a quadratic polynomial. Verify directly by quantiles.
    p=.2
    sd=math.sqrt(p*(1-p))
    half=1/(2*sd)
    def density(x):
        return np.exp(-x*x/2)/np.sqrt(2*np.pi)
    def avg(x):
        shift=abs((1-2*p)*(x*x-1)/(6*sd))
        return shift if shift>half else (half**2+shift**2)/(2*half)
    coeff=2*quad(lambda z: density(z)*avg(z),0.,10,points=[math.sqrt(6)])[0]
    print("Asymmetric lattice, predicted sqrt(n) W1",round(coeff,9))
    for n in (100,400,1600,6400):
        k=np.arange(n+1)
        logmass=gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)
        w=np.exp(logmass+k*np.log(p)+(n-k)*np.log(1-p))
        w=w/np.sum(w)
        x=(k-n*p)/(math.sqrt(n)*sd)
        z=ndtri(np.minimum(1.,np.r_[0.,np.cumsum(w)]))
        z[-1]=np.inf
        mid=np.minimum(np.maximum(x,z[:-1]),z[1:])
        val=x*(2*ndtr(mid)-ndtr(z[:-1])-ndtr(z[1:]))
        val+=2*density(mid)-density(z[:-1])-density(z[1:])
        est=math.sqrt(n)*sum(val)
        print(f"  n={n:5d}   {est:.9f}")
        assert abs(est-coeff)<2/math.sqrt(n)
    assert abs(est-coeff)<1e-3

def check_three():
    p,tau,sigma,k4=exact()
    raw,C,delta,J2=data(p,tau,sigma,k4)
    print("Delta %.9f  squared norm of J %.9f"%(delta,J2))
    print("  n      n W2     scaled series / Delta     periodic / Delta")
    for n in (128,256,512,1024,2048,4096):
        actual=direct(n,p,tau,sigma)
        predicted=math.sqrt(J2+energy(raw,tau,n))/delta
        periodic=math.sqrt(J2+energy(C,tau,n))/delta
        again=math.sqrt(J2+energy(C,tau,n*tau**2))/delta
        assert abs(periodic-again)<1e-7
        print(f"{n:5d}   {actual:.8f}      {predicted:.8f}              {periodic:.8f}")
        assert abs(actual-predicted)<.15
    assert abs(actual-predicted)<.01

def periods():
    # The reflected period uses a unit of norm -1 in two examples,
    # and a unit of norm +1 in the third.
    for d,r,sigma in [(2,1+sp.sqrt(2),-1),(5,2+sp.sqrt(5),-1),(3,2+sp.sqrt(3),1)]:
        beta=sp.sqrt(d)
        C=sp.Matrix([[beta,1],[-beta,1]])
        U=sp.simplify(C.inv()*sp.diag(sigma/r,r)*C)
        assert all(u.is_integer for u in U) and U.det()==sigma
        assert sp.simplify(C*U-sp.diag(sigma/r,r)*C)==sp.zeros(2)
        assert sp.simplify(U.trace()-(r+sigma/r))==0
        print("Exact profile symmetry for sqrt(%d) at multiplier %s, determinant %d"%(d,r,sigma))
    # A finite collection of atoms with equal moments is recovered
    # by the polynomial recurrence used in the identification proof.
    z=[sp.Rational(i,19) for i in [3,5,6,7,10,11,15]]
    w=[sp.Rational(i,27) for i in [11,5,4,8,7,9,10]]
    c=z[3]
    b=sp.Symbol("b")
    for n in range(10):
        poly=sp.Poly((1-(b-c)**2)**n,b)
        total=sum(a*sum(v*x**k for x,v in zip(z,w)) for (k,),a in poly.terms())
        assert total==sum(v*(1-(x-c)**2)**n for x,v in zip(z,w))
    print("Exact tests of the atom-isolating polynomial passed")

def quadrature():
    print("  m    minimum weight    first unmatched cumulant     smallest singular value")
    for m in range(2,9):
        eps=.01
        coef=np.zeros(m+2)
        coef[-1],coef[1]=1.,eps
        nodes=np.polynomial.hermite_e.hermeroots(coef)
        assert np.isrealobj(nodes)
        H=np.array([eval_hermitenorm(j,nodes) for j in range(m+3)])
        w=np.linalg.solve(H[:m+1],np.eye(m+1)[0])
        assert min(w)>0 and abs(w @ H[m+1])<1e-8
        k=w @ H[m+2]
        assert abs(k+eps)<1e-8
        B=H[2:m+2,:-1]-H[2:m+2,-1,None]
        sv=np.linalg.svd(B,compute_uv=False)[-1]
        assert sv>1e-6
        print(f"{m:3d}      {min(w):.8f}          {k:.10f}              {sv:.8f}")

def excursion():
    # The simultaneous approximation scaling, using Fibonacci denominators.
    phi=(1+math.sqrt(5))/2
    a,b=1,1
    print("    q     level     t_n         x_t * level         |y_t|")
    for j in range(2,30):
        a,b=b,a+b
        if j in (8,12,16,20,24,28):
            q=a
            # One-dimensional analogue at levels no larger than the
            # reciprocal product of the particular approximation.
            level=1/(q*abs(b-phi*q))
            n=round((q*level)**2)
            x=q/math.sqrt(n)
            y=abs(b-phi*q)*math.sqrt(n)
            assert abs(x*level-1)<1/n and abs(y-1)<1/n
            print(f"{q:7d}   {level:.5f}  {math.log(n)/2:9.5f}   {x*level:.10f}    {y:.10f}")

if __name__=="__main__":
    print("Python",platform.python_version(),"numpy",np.__version__,"scipy",scipy.__version__,"sympy",sp.__version__)
    asymmetric_binomial()
    check_three()
    periods()
    quadrature()
    excursion()
    print("Direct quantile and truncated spectral values are numerical diagnostics.")
