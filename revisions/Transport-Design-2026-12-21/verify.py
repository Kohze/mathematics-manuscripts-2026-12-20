"""Exact companion checks for Sharp atom counts for moment matching and Gaussian transport.
Python 3.9+ with SymPy. No network, external data or random seed is needed.
"""
from fractions import Fraction as F
import math
import sympy as sp


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def planar_coefficients():
    # z in the manuscript is called s here. Derive the fourth moments
    # directly from the orthonormal-basis identity (48).
    s,h,A,B,C,D=sp.symbols('s h A B C D')
    u=1/s-s
    x,b,c,y=A-u,B,C+s,D-h
    p,q,r=b*y-c*c,b*c-x*y,x*c-b*b
    w1=[u*u-2-3*u*A/2,-(2*u-s)*B/2,s*s-1-(u-2*s)*C/2,-s*h+3*s*D/2]
    w2=[0,s*s-1+s*A-h*B/2,-s*h+2*s*B-h*C,h*h+s*s-2+3*s*C-3*h*D/2]
    P=lambda w:p*w[0]+q*w[1]+r*w[2]
    Q=lambda w:p*w[1]+q*w[2]+r*w[3]
    L=sp.expand((P(w1)*Q(w2)-P(w2)*Q(w1))*4*s**3)
    S = [u, 0, -s, h]
    target = [A, B, C, D]
    for i, W in enumerate((w1, w2)):
        chol = [[S[i]/2, 0], [S[i+1], S[i+2]/2]]
        for k in range(4):
            j, l, m = [0]*(3-k) + [1]*k
            M4 = int(j == l and m == i) + sum(S[j+l+t]*S[m+i+t] for t in (0, 1))
            mean = sum(int(v == i and v1 == v2)
                       for v, v1, v2 in ((j,l,m), (l,m,j), (m,j,l)))
            flow = sum(chol[v][t]*target[k-v+t] for v in (j,l,m) for t in (0, 1))
            check(sp.expand(W[k] - (M4-mean-flow)) == 0, "weight derivative")
    check(sp.expand(p*x+q*b+r*c)==0 and sp.expand(p*b+q*c+r*y)==0, "two projection identities")
    poly = sp.Poly(L, s, h)
    for mon, value in [((6,3),B*C), ((5,3),2*B*(A*C-B**2-1))]:
        check(sp.expand(poly.coeff_monomial(mon) - value) == 0, "cubic coefficient")
    factor = -2*(A*s+s**2-1)**2*(C*s**2-C-2*s)*(A*s-C**2-2*C*s-1)
    check(sp.expand(L.subs(B,0).coeff(h,2)-factor) == 0, "quadratic coefficient")
    print("Planar cubic: 8 derivative entries, 2 projection identities, 3 polynomial certificates passed.")


def gaussian(i, variance):
    if i % 2:
        return F(0)
    return math.prod(range(1, i, 2))*variance**(i//2)


def rule(nodes, scale, S, T, degree, det):
    S, T = F(S), F(T)
    check(len(set((x,y) for x,y,_ in nodes)) == len(nodes), "duplicate")
    check(all(w > 0 for x,y,w in nodes), "nonpositive mass")
    for ell in range(degree+1):
        for j in range(ell+1):
            i = ell-j
            m = F(sum(x**i*y**j*w for x,y,w in nodes), scale)
            check(m == gaussian(i,S)*gaussian(j,T), ("moment", i, j))
    cols = []
    for x,y,_ in nodes:
        row = [1, x**3-3*S*x, (x*x-S)*y, x*(y*y-T), y**3-3*T*y]
        if degree == 4:
            row += [x**4-6*S*x*x+3*S*S, (x**3-3*S*x)*y, (x*x-S)*(y*y-T),
                    x*(y**3-3*T*y), y**4-6*T*y*y+3*T*T]
        cols.append(row)
    check(sp.Matrix(cols).det() == det != 0, "Hermite determinant")
    print(f"{len(nodes)} sites: integer coordinates, positive masses, all moments through {degree}, determinant {det}.")


def three_sites():
    # Eliminate the third site using the sum-zero convention, and b_0
    # using the cube equation. Independent cross checks of (35) and (36).
    a,b,u,v,t = sp.symbols("a b u v t")
    c = -a-b
    a0 = -a*b-a*c-b*c
    b0 = a*b*c
    P = (t-a)*(t-b)*(t-c)
    check(sp.expand(P-(t**3-a0*t-b0)) == 0, "depressed cubic")
    check(sp.expand(sp.discriminant(P,t)-4*a0**3+27*b0**2) == 0, "discriminant")
    check(sp.expand(sp.discriminant(t**3+u*t**2-3*t-u,t)-4*u**4-36*u**2-108) == 0,
          "normalized discriminant")
    # Centered Gaussian moments through order four.
    H = sp.Matrix([[1,0,v],[0,v,0],[v,0,3*v*v]])
    check(sp.expand(H.det()-2*v**3)==0, "Gram determinant")
    print("Three scalar sites: centered cubic, both discriminants and Gram determinant passed.")


def weights(rate, cutoff):
    # Unnormalized Poisson weights with a geometric tail majorant.
    seq = [F(1)]
    for i in range(1, cutoff+1):
        seq.append(seq[-1]*rate/i)
    tail = seq[-1]*rate/(cutoff+1)/(1-F(rate,cutoff+2))
    return seq, tail


def decimal(k, digits):
    return f"{k//10**digits}.{k%10**digits:0{digits}d}"


def enclose_test(test, bound, digits):
    # test gives an interval for a function strictly increasing across zero.
    N = 10**digits
    lo, hi = 0, bound*N
    check(test(F(lo))[1] < 0 and test(F(bound))[0] > 0, "initial bracket")
    while hi-lo>1:
        m = (lo+hi)//2
        a,b = test(F(m,N))
        if a>0:
            hi=m
        elif b<0:
            lo=m
        else:
            raise ArithmeticError("series cut too short")
    return lo, hi


def switch(rate):
    seq,tail = weights(rate, 40)
    v = sum(w/i for i,w in enumerate(seq) if i)-1
    return v, v+tail


def poisson(rate, digits=15):
    seq,tail = weights(F(rate), 120)
    total = sum(seq)
    def BA(a):
        s = 1 + sum(w*(a*a-i)/(a+i)**2 for i,w in enumerate(seq) if i)
        return s-tail,s+tail
    N=10**digits
    if BA(F(0))[0] > 0:
        l=h=0
    else:
        l,h=enclose_test(BA,10,digits)
    def B(a):
        return 1+sum(w*(a/(a+i))**2 for i,w in enumerate(seq) if i)
    bot = N*B(F(l,N))/(total+tail)
    top = N*(B(F(h,N))+tail)/total
    print("Poisson mean",rate,"alpha in",decimal(l,digits),"to",decimal(h,digits),
          "risk factor in",decimal(math.floor(bot),digits),"to",decimal(math.ceil(top),digits))


if __name__ == "__main__":
    three_sites()
    planar_coefficients()
    rule([[3,3,84],[-3,3,84],[2,-7,81],[-2,-7,81],[0,9,70]], 400, F(27,5), F(189,5), 3, -470292480)
    rule([[5,-3,1],[-5,-3,1],[0,-3,48],[1,-1,125],[-1,-1,125],[1,0,200],[-1,0,200],[2,2,25],[-2,2,25],[0,2,150]], 900, 1, F(5,3), 4, -613416960000)
    lo,hi = enclose_test(switch,1,20)
    print("Poisson switch in",decimal(lo,20),"to",decimal(hi,20))
    for value in (1,5,20):
        poisson(value)
