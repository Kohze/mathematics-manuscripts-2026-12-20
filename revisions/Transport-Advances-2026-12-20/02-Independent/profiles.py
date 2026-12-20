"""Numerical tests for Sections 18 and 19. Only the interval script certifies the threshold."""
import numpy as np
from scipy.integrate import quad
from scipy.special import beta
from math import sqrt,pi,exp,log,cos,sin
import sympy as sp

tau=(1+sqrt(5))/2
omega=pi/log(tau)
# Rounded harmonics used as a finite trigonometric test function.
a=np.array([.12391316317426061,-1.1527e-5+1.9060e-5j,-7.281e-10+9.555e-10j])
v=1j*np.arange(3)*omega
def trig(coef,t):
    b=coef*np.exp(t*v)
    return (b[0]+2*b[1:].sum()).real
def F(t,C):
    return 10*C-trig(.5*(5-2*v)*(4-2*v)*a,t)
def residual(t,C):
    return 60*C-trig(.5*(6-2*v)*(5-2*v)*(4-2*v)*a,t)
def K(t,C):
    return quad(lambda z:2*(exp(-4*z)-exp(-5*z))*F(t+2*z,C),0,16,epsabs=2e-14,epsrel=1e-12,limit=250)[0]
def theta(t):
    x=2*t-log(8*t)
    for _ in range(5): x-=(x+log(4*x)-2*t)/(1+1/x)
    return x
def actual(t,C):
    u=theta(t)
    return quad(lambda z:2*(exp(-4*z)-exp(-5*z))*(theta(t+z)/u)**2*F(theta(t+z)+log(5),C),0,16,epsabs=1e-14,epsrel=1e-12,limit=250)[0]
def check_tail():
    x,y=sp.symbols('x y')
    assert sp.simplify(2*(1/(4-x)-1/(5-x))*(5-x)*(4-x)/2)==1
    assert sp.simplify(-6+(2*x/(x+1))*(3+2/x)+2/(x+1))==0
    assert sp.expand((3+2*y**4)+6*y**2+y**4-3*(1+y**2)**2)==0
    for q in (1.1,1.5,2.,3.7,7.25):
        nu=2+2*q
        val=quad(lambda u:q*u**(q-1)*(1-u)**(nu-q-1),0,1,epsabs=1e-15,epsrel=1.e-11)[0]
        assert abs(val-q*beta(q,nu-q))<1e-12
    from scipy.special import loggamma
    for q in (1.1,1.5,2.,3.7,7.25):
        nu=2+2*q
        def error(m):
            return exp((loggamma(q+1)+loggamma(nu-q-1j*m)-loggamma(nu-1j*m)).real)/m
        exponent=log(error(1024)/error(4096))/log(4)
        print('inverse stability, q, observed power, target',q,exponent,q+1)
        assert abs(exponent-(q+1))<.001
    grid=np.arange(1024)*2*pi/(omega*1024)
    for C in (.1245,.125):
        m=min(residual(t,C) for t in grid)
        err=max(abs(K(t,C)+trig(a,t)-C) for t in grid[::64])
        print('C, lowest monotonicity margin, inverse error',C,m,err)
        assert err<1e-11
        assert (m>0)==(C>.12494)
    # Test the original layer integral at the two phases with the oscillatory log correction.
    print('phase, log(n), arithmetic, actual tail, combined')
    for phase in (1.2,1.8):
        for j in (20,100,500,2500):
            u=log(phase/5)+2*j*log(tau)
            t=(u+log(4*u))/2
            A=trig(a,u+log(5)); tail=actual(t,.125)
            print(phase,round(u,2),round(A,10),round(tail,10),round(A+tail,10))
            assert abs(A+tail-.125)<.005/u
        assert abs(A+tail-.125)<1e-6
    print('Inverse and tail tests passed.')
if __name__=='__main__':check_tail()
