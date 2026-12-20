"""Independent finite controls for the preprint. No simulation or random seed."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, pi, sqrt, fsum
from scipy.special import ndtr
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar

def phi(x):
    return exp(-x*x/2)/sqrt(2*pi)

def H(r,x):
    return ndtr(x-r)-ndtr(x)+(r+r*r*x/2)*phi(x)

def primitive(r,x):
    def psi(z):
        return z*ndtr(z)+phi(z)
    return psi(x-r)-psi(x)+r*ndtr(x)-r*r*phi(x)/2

def roots(r):
    # For the parameter range below, both zeros are in [-4, r+4].
    return brentq(lambda x:H(r,x),-4,0),brentq(lambda x:H(r,x),0,r+4)

def norm(r):
    lo,hi=roots(r)
    return 2*(primitive(r,hi)-primitive(r,lo))

def scalar():
    print('Scalar checks, double precision. Bounded searches are illustrative only.')
    pos=0
    for r in (.25,.5,1,1.5,2,2.5,3,4,5,6,8):
        lo,hi=roots(r)
        assert lo<0<hi and hi>pos
        pos=hi
        assert H(r,0)>0
        direct=quad(lambda x:abs(H(r,x)),-15,r+15,points=[lo,hi],epsabs=1e-11)[0]
        assert abs(norm(r)-direct)<2e-10
        assert abs(quad(lambda x:H(r,x),-15,r+15)[0])<2e-10
        for x in (-2.,-.3,0.,.4,1.5):
            assert abs(H(-r,x)+H(r,-x))<1e-13
            assert abs(H(r,x)/phi(x)-(r+r*r*x/2-
                   quad(lambda t:exp(x*t-t*t/2),0,r)[0]))<1e-10
    print('11 root pairs and quadratures, 55 reflection and integral checks passed')
    for p in (2.25,2.5,2.75):
        result=minimize_scalar(lambda r:-norm(r)/r**p,bounds=(.25,10),method='bounded')
        assert result.success
        r=result.x
        symmetric=quad(lambda x:abs(H(r,x)+H(-r,x))/2,-20,20,
                       points=[-r,0,r],limit=250,epsabs=1e-9)[0]/r**p
        assert 0<symmetric<-result.fun
        print('p %.2f   candidate r %.4f   value %.7f   symmetric %.7f' %
              (p,r,-result.fun,symmetric))

def covariance():
    # Finite categorical law, two nonorthogonal displacements.
    # Check every entry exactly including mean subtraction.
    for N in (10,100,10000):
        a=[(2,-1),(1,3)]
        prob=[F(1,400*N),F(1,900*N)]
        prob0=1-sum(prob)
        ell=[sum(q*z[i] for q,z in zip(prob,a)) for i in range(2)]
        sigma=[[F(2),F(1,3)],[F(1,3),F(1)]]
        raw=[[sum(q*z[i]*z[j] for q,z in zip(prob,a))
              for j in range(2)] for i in range(2)]
        C=[[(sigma[i][j]/N-raw[i][j]+ell[i]*ell[j])/prob0
           for j in range(2)] for i in range(2)]
        assert C[0][0]>0 and C[0][0]*C[1][1]>C[0][1]**2
        for i in range(2):
            assert sum(q*(z[i]-ell[i]) for q,z in zip(prob,a))==prob0*ell[i]
            for j in range(2):
                out=prob0*(C[i][j]+ell[i]*ell[j])
                out+=sum(q*(z[i]-ell[i])*(z[j]-ell[j]) for q,z in zip(prob,a))
                assert N*out==sigma[i][j]
    print('3 exact two-dimensional mean and covariance checks passed')

def blocks():
    # Scalar realization. Evaluate the actual per-vertex moment and the
    # zero/one/many split of the rare count for nondivisible lengths too.
    p,theta,a=2.5,.85,3.
    for D,t in ((1,.5),(2,1.),(3,1.),(9,1.5)):
        for n in (10**12+1,10**18+5,10**24+7):
            N=n//D
            f=N*D/n
            e=D**(p-1)*n**(1-p/2)
            h=e**(1/(4*p))
            b=1-(t/D)**(p/2)
            rho=theta*b*f*e/(N*a**p)
            q=sqrt((t/N-rho*(1-rho)*a*a)/(1-rho))
            law=[(rho,a*(1-rho)),((1-rho)/2,q-rho*a),((1-rho)/2,-q-rho*a)]
            assert abs(N*fsum(w*z*z for w,z in law)-t)<1e-12
            assert fsum(w*abs(z*sqrt(n)/D)**p for w,z in law)<1
            assert q+rho*a<h<a*(1-rho)
            assert N*(N-1)*rho**2<e**2
    print('12 per-vertex moments, cutoffs and factorial-moment checks passed')

def cycles():
    for n in range(4,61):
        k=n//2
        colors=[{(2*j+i)%n for j in range(k)} for i in range(n)]
        assert all(sum(v in c for c in colors)==k for v in range(n))
        assert all(all((v+1)%n not in c for v in c) for c in colors)
        assert 2*k>=n-1
        assert all(not all((u-v)%n in (1,n-1) for u,v in combinations(B,2))
                   for B in combinations(range(n),3))
    print('57 even and odd cycles checked for color multiplicity and missing triangles')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled')
    scalar()
    covariance()
    blocks()
    cycles()
    print('Finite controls passed. These checks do not prove the limit theorems.')
