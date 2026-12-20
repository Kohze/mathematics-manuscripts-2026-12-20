"""Independent finite checks for the exact simplex manuscript.
Requires Python 3, mpmath and sympy. These checks do not prove a uniform limit.
"""
from itertools import product
from math import comb
import sympy as sp
import mpmath as mp
Q = sp.Rational


def check_formula():
    d=sp.symbols('d',positive=True)
    m=d+1
    energy=(d*(13*m-14)**2
            +6*(25*(d**4+d)/m+10*d**2+d*(d+2)/3))/72**2
    hb=4*2*d*(d-1)*(5*d-7)/36**2
    cubic=2*8*d*(d-1)*(d-2)/(3*36**2)
    metric=d*(d-1)/108
    val=sp.factor(energy-hb-cubic-metric)
    assert sp.simplify(val-d*(413*d**2+858*d-191)/15552)==0
    print("Combined symbolic coefficient in unscaled W2^2:",val)


def check_vertices(vertices):
    """Build the Hermite equations directly from the coordinates of the atoms."""
    m=len(vertices)
    d=m-1
    y=[sp.Matrix([sp.sympify(v) for v in row]) for row in vertices]
    zz=sp.symbols("z0:"+str(d),real=True)
    z=sp.Matrix(zz)
    def expect(f):
        return sum(c*sp.prod(sp.factorial2(k-1) for k in powers)
                   for powers,c in sp.Poly(f,*zz).terms() if not any(k%2 for k in powers))
    def adjoint(f,theta):
        return sum(t*(v*f-sp.diff(f,v)) for v,t in zip(zz,theta))
    def power(f,theta,k):
        for _ in range(k):
            f=sp.expand(adjoint(f,theta))
        return f
    def laplace_adjoint(f):
        return sum(power(f,e,2) for e in sp.eye(d).columnspace())
    def grad(f):
        return sp.Matrix([sp.diff(f,v) for v in zz])
    def solve(rhs):
        rhs=sp.expand(rhs)
        assert expect(rhs)==0
        if rhs==0: return sp.S.Zero
        # Descending homogeneous terms, not a basis-specific Hermite expansion.
        a=sp.S.Zero
        for k in range(sp.Poly(rhs,*zz).total_degree(),0,-1):
            residue=sp.expand(rhs-sum(v*sp.diff(a,v)-sp.diff(a,v,2) for v in zz))
            a+=sum(c*sp.prod(v**e for e,v in zip(exps,zz))
                   for exps,c in sp.Poly(residue,*zz).terms() if sum(exps)==k)/k
        assert sp.expand(rhs-sum(v*sp.diff(a,v)-sp.diff(a,v,2) for v in zz))==0
        return sp.expand(a-expect(a))
    assert sum(y,sp.zeros(d,1)) == sp.zeros(d,1)
    assert sum((a*a.T for a in y),sp.zeros(d,d))==m*sp.eye(d)
    f1=sum(power(sp.S.One,v,3) for v in y)/(6*m)
    f2=(sum(power(sp.S.One,v,4) for v in y)/m
        -3*laplace_adjoint(laplace_adjoint(sp.S.One)))/24
    f2+=sum(power(f1,v,3) for v in y)/(12*m)
    psi=solve(f1)
    b=grad(psi)
    H=sp.hessian(psi,zz)
    D2=((z.dot(b)-H.trace())**2-b.dot(b)-(H*H).trace())/2
    chi=solve(f2-D2-Q(m+2,24)*(z.dot(z)-d))
    cubic=sum(sp.diff(psi,zz[i],zz[j],zz[l])*b[i]*b[j]*b[l]
              for i,j,l in product(range(d),repeat=3))
    # Uniform facet coordinates, weight area / (volume * edge length)=1/m^2.
    curvature=-sp.S.One*sum(expect(((H*(a-bb)).dot(w))**2) for a,bb,w in product(y,repeat=3)
                   if a!=bb and a!=w and bb!=w) / (24*m*m)
    energy=expect(grad(chi).dot(grad(chi)))
    corr=sp.simplify(energy-expect((H*b).dot(H*b)+cubic/3)+curvature)
    first=expect(b.dot(b))+Q(d*(m+2),12)
    print("Direct simplex d=%d. Leading, second potential energy, metric, second:"%d,
          first,energy,curvature,corr)
    assert first==Q(d*(5*d+7),36)
    assert curvature==-Q(d*(d-1),108)
    assert corr==Q(d*(413*d*d+858*d-191),15552)


def scalar(n):
    """Exact 1D monotone coupling differentiated at a symmetric binomial law."""
    mp.mp.dps=50+int(n*0.302)
    p=[mp.mpf(comb(n,k))/2**n for k in range(n+1)]
    y=[(2*k-n)/mp.sqrt(n) for k in range(n+1)]
    # At zero additional mass, one raw point +3 contributes k=2, all others
    # are ordinary Bernoulli labels. Send the one impossible endpoint to k=n/2.
    dp3=[n*((mp.mpf(comb(n-1,k-2))/2**(n-1) if k>=2 else mp.mpf(0))-p[k])
         for k in range(n+1)]
    dp3[n//2]+=mp.mpf(n)/2**(n-1)
    assert abs(sum(dp3))<mp.mpf("1e-40")
    F=F1=F2=F3=I=I2=I3=mp.mpf(0)
    for k in range(n):
        F+=p[k]
        F1+=p[k]*(4*k-2*n)
        F2+=p[k]*((4*k-2*n)**2-4*n)
        F3+=dp3[k]
        z=mp.sqrt(2)*mp.erfinv(2*F-1)
        g=mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)
        I+=g
        I2-=F1**2/g+z*F2
        I3-=z*F3
    step=2/mp.sqrt(n)
    scaled=n*(2-2*step*I)
    second=-2*n*step*(I2+4*I)
    additional=n*(sum(a*x*x for a,x in zip(dp3,y))-8-2*step*(I3-4*I))
    # Limiting derivatives for the two scalar paths are 40/9 and -8/3.
    return n*(scaled-mp.mpf(1)/3),second,additional,32*scaled-second


if __name__=="__main__":
    check_formula()
    check_vertices([(-1,),(1,)])
    check_vertices([(sp.sqrt(2),0),(-sp.sqrt(2)/2,sp.sqrt(6)/2),
                    (-sp.sqrt(2)/2,-sp.sqrt(6)/2)])
    check_vertices([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])
    print("n, n*(F_n-1/3), primary curvature, additional derivative, deficit curvature")
    for n in (16,32,64,128,256):
        a,b,c,e=scalar(n)
        print(n,*[mp.nstr(v,14) for v in (a,b,c,e)])
        assert e>0
    assert abs(a-5/72)<0.002 and abs(b-40/9)<0.1 and abs(c+8/3)<0.2
    print("Direct coefficient checks and scalar derivative regressions passed.")

