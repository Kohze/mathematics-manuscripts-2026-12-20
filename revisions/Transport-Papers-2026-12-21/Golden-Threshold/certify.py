"""Rigorous evaluation of the golden-ratio threshold in Eq. (65).
Run python -B certify.py with python-flint 0.9.0. Do not disable assertions.
"""
import math
from fractions import Fraction
from flint import ctx, arb
if not __debug__:
    raise RuntimeError("Enable assertions.")
ctx.prec = 512
pi=arb.pi()
beta=pi/arb(5).sqrt()
tau=(1+arb(5).sqrt())/2
L=2*tau.log()
omega=2*pi/L
mass=2*pi**4/(75*arb(5).sqrt())
assert mass/(2-mass)<2 and (-pi*omega/2).exp()<arb(1)/20000
assert arb(128)/20000/(1-(arb(3)/2)**6/20000)<arb(1)/100
assert 1<beta<2 and 1<beta**2/arb('1.82') and beta**2/arb('1.78')<2

# Coefficients in units of 1/24 of the exponential. D=t d/dt.
def deriv(poly,sign,constant):
    return [sign*(j*poly[j]-(poly[j-1] if j else 0))+constant*poly[j]
            for j in range(len(poly))]+[-sign*poly[-1]]
p=[[24,24,12,8]]
q=[[60,-150,72,-8]]
for _ in range(2):
    p.append(deriv(p[-1],1,1))
    # Multiply the dual polynomial by 2 with every derivative.
    q.append(deriv(q[-1],-2,1))
assert all(sum(map(abs,poly))<10000 for poly in p+q)
def poly(a,z):
    v=arb(a[-1])
    for c in a[-2::-1]:
        v=v*z+c
    return v

N=18
j=N+1
# Outside the retained square there are 8*j points on shell j.
# 10^6 (1+R)^6 exp(-R) for R=x^2+y^2>=j^2.
assert (arb(j+1)/j)**13 * arb(-2*j-1).exp()<arb(1)/2
tail=16*j*10**6*(1+j*j)**6 * arb(-j*j).exp()
assert tail<arb('1e-130')
data=[]
extra=[]
split=arb(5)/4
for m in range(0,N+1):
    for k in range(-N,N+1):
        if not m and k<0:continue
        x=m+tau*k
        y=m-k/tau
        xx=x*x
        multiplicity=2 if m or k else 1
        e=(-beta*xx).exp()
        b=(beta*xx).sqrt()
        a=e/xx if m or k else arb(0)
        d=e-pi.sqrt()*b*b.erfc()
        assert d>0
        data.append((y*y,a*multiplicity,d*multiplicity))
        e2=(-split*xx).exp()
        b2=beta*(xx/split).sqrt()
        a2=e2/xx if m or k else arb(0)
        d2=(-b2*b2).exp()-pi.sqrt()*b2*b2.erfc()
        extra.append((y*y,a2*multiplicity,d2*multiplicity))

def eval_ewald(t,orders=(0,1,2),cut=beta,samples=data):
    assert arb('1.78')<t<arb('1.82')
    u=beta**2/t
    A=[arb(0) for _ in orders]
    B=[arb(0) for _ in orders]
    for yy,a,d in samples:
        z=t*yy
        w=u*yy
        f=a*(-z).exp()
        g=d*(-w).exp()
        for i,r in enumerate(orders):
            A[i]+=f*poly(p[r],z)
            B[i]+=g*poly(q[r],w)
    return [(t*(A[i]/24-cut)+2*beta*(cut*t).sqrt()*B[i]/(24*2**r))/pi**4
            +arb(0,tail.upper()) for i,r in enumerate(orders)]

def certify():
    t=arb("1.79837")
    for j in range(5):
        d,dd=eval_ewald(t,(1,2))
        t=(t*(-d/dd).exp()).mid()
    # Only signed endpoint evaluations enter the root certificate.
    eps=arb("1e-112")
    lo=t-eps
    hi=t+eps
    assert eval_ewald(lo,(1,))[0]>0
    assert eval_ewald(hi,(1,))[0]<0
    ball=t+arb(0,eps*2)
    val=eval_ewald(ball,(0,))[0]
    alt=eval_ewald(ball,(0,),split,extra)[0]
    assert alt.overlaps(val)
    assert eval_ewald(lo,(1,),split,extra)[0]>0>eval_ewald(hi,(1,),split,extra)[0]
    print('Two Gaussian splits agree, including derivative signs.')
    print('Maximizing t in one period:',ball.str(118))
    print('Maximum:',val.str(115))
    print('Gap to 1/8:',(arb(1)/8-val).str(35))
    assert val.rad()<arb('1e-108')
    n=105
    a=int((val*10**n).floor().unique_fmpz())
    print('Decimal prefix, rounded down:', '0.'+str(a))
    base=Fraction(2*a+1,2*10**n)
    for bound in (100,1000,10000,10**5,10**6,10**9,10**12,10**20,10**40,10**50):
        b=base.limit_denominator(bound)
        error=val-arb(b.numerator)/b.denominator
        print('Denominator <=',bound,'closest to midpoint',b,'difference',error.str(9))
        assert not error.contains(0)
    # Exact rational exclusion using adjacent Farey fractions around the whole interval.
    x=base
    h0,h1,k0,k1=0,1,1,0
    while x.denominator:
        v=x.numerator//x.denominator
        h0,h1=h1,h0+v*h1
        k0,k1=k1,k0+v*k1
        if k0 and min(k0,k1)>=10**50:
            left,right=sorted([Fraction(h0,k0),Fraction(h1,k1)])
            assert right.numerator*left.denominator-left.numerator*right.denominator==1
            assert left<Fraction(a,10**n) and Fraction(a+1,10**n)<right
            print('Adjacent lower:',left)
            print('Adjacent upper:',right)
            print('A rational value needs denominator at least', k0+k1)
            break
        if x==v:raise AssertionError
        x=1/(x-v)
    return val
if __name__=='__main__':certify()
