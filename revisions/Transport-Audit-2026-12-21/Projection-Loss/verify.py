"""Checks for Projection loss in the finite-support central limit theorem.

These are finite calculations only. They neither enumerate the towers in the
proof nor use an observed regression as a proof of the limiting assertions.
"""
import platform
import sympy as sp
import mpmath as mp
import numpy as np
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")

def bracket(Z, W):
    d=Z.cols
    return Z[:d,:].T*W[d:,:] - Z[d:,:].T*W[:d,:]

def slope(Z):
    d=Z.cols
    return Z[d:,:]*Z[:d,:].inv()

def algebra():
    rng=Random(1706)
    count=0
    for d in range(1,7):
        I=sp.eye(d)
        O=sp.zeros(d)
        L=O.col_join(I)
        Z=I.col_join(O)
        for j in range(10):
            raw=sp.Matrix(d,d,lambda a,b:rng.randint(-8,8))
            A=2*(raw+raw.T)+sp.diag(*[(-1)**(a+j)*(200+2*j) for a in range(d)])
            W=Z*A+L
            assert all(v%2==1 for v in bracket(W,sp.ones(2*d,1)))
            assert bracket(Z,Z)==O and bracket(W,W)==O
            B=bracket(Z,W)
            assert B==I or B==-I
            assert abs(Z.row_join(W).det())==1
            assert slope(W)==slope(W).T
            assert slope(W)-slope(Z)==Z[:d,:].inv().T*B*W[:d,:].inv()
            # Check the annihilator exactly on arbitrary lattice combinations.
            a=sp.Matrix([rng.randrange(-7,8) for _ in range(d)])
            b=sp.Matrix([rng.randrange(-7,8) for _ in range(d)])
            assert bracket(Z,Z*a+W*b)==B*b
            L,Z=Z,W
            count+=1
    print("Exact unimodularity, parity, pairing, slope and annihilator checks:",count)

def rational(x):
    return mp.mpf(int(x.p))/mp.mpf(int(x.q))

def single_frame(L,d=2,central=True):
    # A finite analogue of (18)-(25) with one principal frame. The final
    # rational slope is only a high precision stand-in for a nearby limit.
    I=sp.eye(d)
    T=mp.exp(L)
    R0=T**2
    stride=1 if central else 2
    def rounded(x):
        return stride*int(mp.nint(x/stride))
    P=rounded(T)
    Z=sp.Matrix((P*I).col_join(I))
    z=sp.Matrix([j+1 for j in range(d)])
    H=I-2*z*z.T/(z.dot(z))
    A=sp.Matrix(d,d,lambda j,k:rounded(T*rational(H[j,k])/mp.sqrt(L)))
    W=Z*A+I.col_join(sp.zeros(d))
    F=W*(P**4*I)+Z
    theta=slope(F)
    assert theta==theta.T
    metric_inverse=(I+theta**2).inv()
    n=2*int(mp.nint(d*R0**2/(stride*mp.pi**2)))
    K=mp.pi*mp.sqrt(mp.mpf(n)*stride/d)
    energies=[]
    exponents=[]
    relative=[]
    for j in range(d):
        u,v=Z[:d,j],Z[d:,j]
        err=v-theta*u
        # The perpendicular projection of (u,v) to the graph complement.
        res=(-theta).col_join(I)*metric_inverse*err
        assert (I.col_join(theta)).T*res == sp.zeros(d,1)
        w2=K**2*rational(Z[:,j].dot(Z[:,j])-res.dot(res))
        ell=K**2*rational(res.dot(res))/2
        # Product characteristic function at the actual center, computed
        # from the probability weights rather than via exp(-ell).
        single=mp.mpf('0.5')+sum(mp.cos(2*mp.pi*rational(x)) for x in res)/(4*d)
        if not central:
            single=2*single-1
            assert all(v%2 for v in bracket(Z,sp.ones(2*d,1)))
        exact=mp.exp(n*mp.log(single))
        relative.append(abs(exact*mp.exp(ell)-1))
        energies.append(2*(n*exact)**2/w2)
        exponents.append(abs(ell-L))
    return max(exponents),max(relative),sum(energies)/(4*d**3/(stride**2*mp.pi**4))

def frame_tests():
    mp.mp.dps=180
    print("Single-frame test at 180 decimal digits")
    print(" d   L   max exponent error    max relative CF error    energy / prediction")
    for d in (1,2,3):
        for L in (8,12,16,24,32,48):
            h,e,ratio=single_frame(L,d)
            print(f"{d:2d} {L:3d} {float(h):20.10g} {float(e):23.10g}    {mp.nstr(ratio,19)}")
            assert h<mp.mpf(10*d)*L**mp.mpf("1.5")*mp.exp(-L/2)
            assert e < mp.mpf(100*d)*L**2*mp.exp(-4*L)
            if L==48:
                assert abs(ratio-1)<mp.mpf("1e-14")

    print("Even rounding without the central atom, energy / prediction")
    for d in (1,2,3):
        for L in (8,16,32,48):
            h,e,ratio=single_frame(L,d,central=False)
            print(f"d={d} L={L}  {mp.nstr(ratio,19)}")
            assert h<mp.mpf(30*d)*L**mp.mpf("1.5")*mp.exp(-L/2)
            assert e < mp.mpf(200*d)*L**2*mp.exp(-4*L)
            if L==48:
                assert abs(ratio-1)<mp.mpf("1e-14")

def angle_tests():
    rng=np.random.default_rng(42)
    from itertools import combinations,product
    for d in range(2,5):
        N=6
        X=np.eye(d)
        frames=[X]
        for j in range(N-1):
            v=rng.normal(size=d)
            H=np.eye(d)-2*np.outer(v,v)/(v@v)
            X=X@H
            frames.append(X)
        worst=min(abs(np.linalg.det(np.column_stack([frames[i][:,a] for i,a in zip(indices,cols)])))
                  for indices in combinations(range(N),d)
                  for cols in product(range(d),repeat=d))
        assert worst>N**(-8*d*d)
        print(f"Small frame experiment d={d} minimum absolute determinant {worst:.10g}")

if __name__=="__main__":
    print("Python",platform.python_version(),"numpy",np.__version__,"mpmath",mp.__version__,"sympy",sp.__version__)
    algebra()
    frame_tests()
    angle_tests()
