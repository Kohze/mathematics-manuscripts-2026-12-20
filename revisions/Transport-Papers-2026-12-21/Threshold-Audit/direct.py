"""Direct positive lower sums. No Fourier coefficients or Poisson summation.
Requires python-flint and sympy. Run with assertions enabled."""
from flint import arb, ctx
import sympy as sp
ctx.prec=160
if not __debug__: raise RuntimeError('Assertions required')
z=sp.symbols('z')
poly=sp.Integer(5)
for i in [6,5,4]:
    poly=sp.expand((i-2+2*z)*poly-2*z*poly.diff(z))
assert sp.expand(poly/120 - (1+z+z**2/2+z**3/3))==0
d=sp.symbols('d')
assert sp.cancel( 2*(1/(4-d)-1/(5-d))*(4-d)*(5-d)/2 )==1
assert sp.expand((6-2*d)*(5-2*d)*(4-2*d)).subs(d,0)==120
print("Polynomial after differentiation:",poly/120)
pi=arb.pi()
tau=(1+arb(5).sqrt())/2
sig2=1+tau*tau
L=2*tau.log()
average=4/(15*arb(5).sqrt()*L)
v=arb(9)/5
t=arb(17981915)/10**7
c=pi*pi/(5*sig2)
a=b=arb(0)
count=0
for k in range(5001):
    m0=int((k/tau).floor().unique_fmpz())
    for m in range(m0-6,m0+7):
        if k==0 and m<=0:continue
        x=m+tau*k
        y=m-k/tau
        s=y*y
        a+=2*v/(pi*pi*sig2)*(-c*v*s).exp()/(x*x)
        w=t*s
        b+=2*t/(pi**4)*(-w).exp()*(1+w+w*w/2+w**3/3)/(x*x)
        count+=2
    if k in [20,100,500,1000,5000]:
        print('k <=',k,'terms',count,'arithmetic partial',a.str(20),'threshold partial',b.str(20))
print('log-period mean',average.str(34))
assert a>average
assert b>arb('0.1245')
print('strict lower bound on excess over mean at v=9/5:',(a-average).lower())
print('threshold exceeds arithmetic mean and 0.1245')
print('moment requirement for U:',(3+2*tau**4).str(20))
assert 16<3+2*tau**4<36
