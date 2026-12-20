"""Interval certificate for the scalar escape inequality in Excursion-Costs.

Requires python-flint. Run with python escape.py, without -O.
All comparisons that certify signs use real balls or integers. Floating-point
conversion appears only in optional printed diagnostics after the tests.
"""
from flint import arb, ctx
from math import factorial
from importlib.metadata import version

ctx.prec = 160
A = arb
rt2 = A(2).sqrt()
c0 = 1/(2*A.pi()).sqrt()


def phi(x):
    return c0*(-x*x/2).exp()


def Phi(x):
    return (1+(x/rt2).erf())/2


def cell(i,N):
    return A(2*i+1, 1)/(2*N)


def hermite(x,N):
    h = [A(1),x]
    for j in range(1,N):
        h.append(x*h[j]-j*h[-2])
    return h


def poly(c,a):
    s=A(0)
    for u in reversed(c):
        s=s*a+u
    return s+A(0,1)/10**12


def local_curvature(K=100,P=100,H=240):
    # x cells of width 1/K, amplitude cells of width 1/P,
    # h cells of width 1/H starting at 1/12.
    assert P%4==0 and H%12==0
    # Cauchy circle of radius 2 for exp(tx-t^2/2); 2*16*3000*25^2/8^25 < 1e-12.
    assert 2*16*3000*25**2*10**12 < 8**25
    N=24
    coeff=[]
    for j in range(-3*K,3*K):
        x=cell(j,K)
        h=hermite(x,N+2)
        coeff.append((phi(x), [h[m+2]/factorial(m+3) for m in range(N+1)],
                      [(m+2)*h[m+1]/factorial(m+3) for m in range(N+1)],
                      [m*h[m+2]/factorial(m+3) for m in range(1,N+1)],
                      [m*(m-1)*h[m+1]/factorial(m+3) for m in range(2,N+1)]))
    um=[A(i)/H for i in range(H//2+1)]
    max_bound = A(-1)
    for i in range(P//4):
        a=cell(i,P)
        accum = [A(0) for _ in range(H//2)]
        for j,(g,v,dx,da,z) in enumerate(coeff):
            w=poly(v,a)
            # End cells contain -3 and 3. Middle cell contains 0.
            if j in (0,6*K-1):
                assert w>um[-1]
            if j==3*K:
                assert w<0
            ab=abs(w)
            if ab>um[-1]:
                continue
            R=(poly(da,a)**2+poly(dx,a)*poly(z,a))*g
            if not ab>um[H//12]:
                assert R<0, (i,j,w,R)
            for k in range(H//12,H//2):
                if ab>um[k+1]:
                    continue
                if ab<=um[k] or not R<=0:
                    accum[k]+=R.upper()
        for k in range(H//12,H//2):
            assert accum[k]<0, (i,k,accum[k]/K)
            if accum[k]/K>max_bound:
                max_bound=accum[k]/K
    print("0 <= a <= 1/4: strict local curvature. Largest integral upper bound",max_bound,flush=True)

def L(s,d):
    """Gaussian plus a centered uniform. Here s>0, d>=0."""
    if d == 0:
        return s*2*phi(A(1))/3
    r = 1-3*d/s
    lo = r.sqrt() if r>0 else A(0)
    hi = (1+3*d/s).sqrt()
    def f(x): return (x**3+x)*phi(x)
    mass = 2*(Phi(hi)-Phi(lo))
    return ((d/4+s*s/(18*d))*mass + s*s/(18*d)*(f(lo)-f(hi))
            +s/3*(hi*phi(hi)+lo*phi(lo)))


def ceiling(b):
    return int(b.upper().ceil().unique_fmpz())


def nonlocal_bound():
    K,H,S=200,500,10**28
    z={i:A(i)/K for i in range(-22*K,22*K+1)}
    G={i:phi(z[i]) for i in range(-10*K,22*K+1)}
    g={i:ceiling(S*y) for i,y in G.items()}
    T={i:Phi(z[i]) for i in z}
    # For exact r=0 in L, use lo=0. On this grid 6h!=1.
    base = [L(A(1),A(2*k)/H) for k in range(H//2+1)]
    nodes = list(range(K//4,K,K//20))+list(range(K,3*K,K//5))+list(range(3*K,12*K+1,K//2))
    min_buffer=A(1)
    for pos,j in enumerate(nodes):
        a=z[j]
        dx=A(1)/K
        residual = 0
        delta=[[0,0,0] for _ in range(H//2+1)]
        for i in G:
            b=G[i]
            w=(T[i]-T[i-j]-a*b-a*a*z[i]*b/2)/a**3
            y=ceiling(S*abs(w))
            t=g[i]
            assert t>0 and y>=0
            residual+=y
            k=H*y//t+1
            if k<=H//2:
                delta[k][0]-=y
                delta[k][1]+=t
                delta[k][2]+=(y*y+t-1)//t
        p1=p2=0
        step=max(j-nodes[max(pos-1,0)],nodes[min(pos+1,len(nodes)-1)]-j)
        # Trapezoidal loss < .4/K^2, tails < 1e-18.
        # Chord losses in amplitude and smoothing half-width.
        err=A(2)/(5*K*K)+A(1)/10**18 + A(1)/(H*H) + A(1)/96*(step*dx)**2
        for k in range(H//2+1):
            u,v,t=delta[k]
            residual+=u
            p1+=v
            p2+=t
            upper=A(residual)
            if k:
                upper+=A(k*p1)/(2*H)+A(H*p2)/(2*k)
            buffer=base[k]-upper/(S*K)-err
            assert buffer>A(1)/20000,(a,k,buffer)
            if buffer<min_buffer:
                min_buffer=buffer
    print("1/4 <= a <= 12: positive chord margins at all",len(nodes)*(H//2+1),"grid points")
    print("Smallest margin after error allowances",min_buffer)
    assert 2*A(1)/144+c0/12 < base[-1]-A(1)/4
    print("a >= 12: strict tail comparison passed")


if __name__=="__main__":
    print("python-flint",version("python-flint"),"at",ctx.prec,"bits")
    local_curvature()
    nonlocal_bound()

