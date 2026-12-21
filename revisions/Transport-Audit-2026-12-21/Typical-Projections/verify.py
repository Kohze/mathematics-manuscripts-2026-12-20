"""Finite checks for Typical projection loss and Gaussian limits.
Use Python with assertions enabled. No asymptotic hitting times are simulated.
"""
import platform
import math
from fractions import Fraction
import sympy as sp
import numpy as np
import scipy
from scipy.optimize import root

if not __debug__:
    raise RuntimeError("Enable assertions")

def exact_fourier():
    z=sp.symbols("z")
    phi=sp.cyclotomic_poly(5,z)
    modes=[1,-1,3,-3]
    J=sp.Matrix([[(z**((m*j)%5)-z**((m*4)%5))*sp.Rational(-3 if abs(m)==1 else 1,8)
                   for j in range(4)] for m in modes])
    det=sp.rem(sp.expand(J.det()),phi,z)
    # Here we use conjugation z -> z**4 in Q[z]/Phi_5.
    norm=sp.rem(sp.expand(det*det.subs(z,z**4)),phi,z)
    # Subtract the last DFT column from the other four. Expansion on the
    # constant row gives the full 5-by-5 determinant, with squared norm 5**5.
    assert norm==sp.Rational(5**5*3**4,8**8)
    print("Exact Fourier determinant squared in probability coordinates",norm)

def sqrtmat(B):
    eig,V=np.linalg.eigh(B)
    assert eig.min()>0
    return (V*np.sqrt(eig)) @ V.T

def c3(coords,q):
    w=np.r_[q,1-q.sum()]
    x,y=(coords-w @ coords).T
    return np.array([w @ v for v in [x**3,x*x*y,x*y*y,y**3]])

def pentagon():
    a=np.arange(5)*2*np.pi/5
    coords=np.c_[np.cos(a),np.sin(a)]
    x,y=coords.T
    M=np.array([x**3-1.5*x,x*x*y-.5*y,x*y*y-.5*x,y**3-1.5*y])
    J=M[:,:4]-M[:,4:]
    eps=1e-6
    q=np.ones(4)/5
    approx=np.array([(c3(coords,q+e*eps)-c3(coords,q-e*eps))/(2*eps) for e in np.eye(4)]).T
    assert np.max(abs(J-approx))<1e-9
    print("Pentagon Jacobian singular values",np.linalg.svd(J,compute_uv=False))
    positions=coords+np.array([[.012,-.003],[-.008,.01],[.003,.009],[.002,-.008],[-.007,.002]])
    sol=root(lambda u:c3(positions,u),q,tol=1e-12)
    w=np.r_[sol.x,1-sol.x.sum()]
    err=np.max(abs(c3(positions,sol.x)))
    assert err<1e-12 and w.min()>.15
    print("Nearby probabilities",w,"third tensor error",err)
    diff=positions[1:]-positions[0]
    L=diff @ np.linalg.inv(diff[:2])
    A=L[2:]
    Q=np.diag(w[1:])-np.outer(w[1:],w[1:])
    K=sqrtmat(Q)
    G=K @ L @ np.linalg.inv(sqrtmat(L.T @ Q @ L))
    C=np.linalg.qr(G,mode="complete")[0][:,2:]
    O=np.c_[G,C].T
    if np.linalg.det(O)<0:
        O[-1]*=-1
    assert np.linalg.norm(O @ O.T-np.eye(4))<1e-12
    F=2*np.pi*O @ K
    h=np.linalg.det(F)**.25
    S=np.eye(4)
    S[2:,:2]=-A
    B=F @ np.linalg.inv(S)/h
    assert np.linalg.norm(B[2:,:2])<1e-12 and abs(np.linalg.det(B)-1)<1e-12
    print("Covariance eigenvalues",np.linalg.eigvalsh(L.T @ Q @ L))
    print("Lower-left block residual",np.linalg.norm(B[2:,:2]),"determinant",np.linalg.det(B))
    assert np.linalg.norm(h*B @ S-F)<1e-12

def support_axis():
    # A centered but asymmetric axis with three different radii.
    # Append d-1 symmetric pairs on independent axes. The exceptional axis
    # spans the one-dimensional kernel in Appendix A.
    for d in range(2,8):
        I=sp.eye(d)
        X=I.col_join(-2*I[:1,:]).col_join(3*I[:1,:]).col_join(-I[1:,:])
        p=sp.Matrix([5]+[1]*(d-1)+[4,1]+[1]*(d-1))
        p=p/sum(p)
        D=sp.diag(*p)
        L=X.T*D
        C=L.col_join(sp.eye(2*d+1)[:d,:])
        assert C.rank()==2*d and len(C.nullspace())==1
        assert X.T*p==sp.zeros(d,1)
        for i in range(d):
            col=X[:,i]
            sq=col.applyfunc(lambda z:z**2)
            cu=col.applyfunc(lambda z:z**3)
            assert L*sq==sp.zeros(d,1)
            assert all(col.multiply_elementwise(X[:,j]).is_zero_matrix for j in range(d) if i!=j)
            c=p.dot(sq.applyfunc(lambda z:z*z))/p.dot(sq)
            f=cu-c*col-(1-c)*sq
            assert C*f==sp.zeros(2*d,1)
            assert (f==sp.zeros(2*d+1,1))==(i!=0)
            assert (c==1)==(i!=0)
    print("Appendix A: isolated-axis residuals, exact rank and periods, dimensions 2 through 7")

def moment_counts():
    # The constant coefficient of powers of sum(z^m+z^-m)
    # counts signed relations. Each of three clusters contains two
    # harmonics and has an internal relation. Cross-cluster relations
    # up to order 8 should split at the chosen gap.
    def counts(modes,k):
        current={0:1}
        out=[1]
        for j in range(k):
            nxt={}
            for index,count in current.items():
                for m in modes:
                    for sign in (-1,1):
                        val=index+m*sign
                        nxt[val]=nxt.get(val,0)+count
            current=nxt
            out.append(current.get(0,0))
        return out
    def add(a,b):
        return [sum(math.comb(j,i)*a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]
    groups=[[1,2],[50,100],[2500,5000]]
    direct=counts(sum(groups,[]),8)
    split=[1]+[0]*8
    for g in groups:
        split=add(split,counts(g,8))
    assert split==direct
    print("Independent-cluster equality through degree eight",direct)
    c=counts([1],8)
    powers=[1]+[0]*8
    for i in range(1,129):
        powers=add(powers,c)
        if i in (4,16,64,128):
            result=[Fraction(powers[2*j],powers[2]**j) for j in (2,3,4)]
            assert result[0]==3-Fraction(3,2*i)
            print("Unit variance moments 4,6,8 at",i,"waves",*(float(x) for x in result))

if __name__=="__main__":
    print("Python",platform.python_version(),"numpy",np.__version__,"scipy",scipy.__version__,"sympy",sp.__version__)
    exact_fourier()
    pentagon()
    moment_counts()
    support_axis()
