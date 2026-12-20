"""Rigorous enclosures for the golden-ratio example. Requires python-flint 0.9.0."""
from flint import arb, acb, ctx
ctx.prec = 140
pi = arb.pi()
root = arb(5).sqrt()
tau = (1 + root) / 2
L = 2 * tau.log()
w = 2 * pi / L
c = pi**2 / (5 * (1 + tau**2))
mass = 2 * pi**4 / (75 * root)
scale = 10 / (pi**4 * L)
mean = mass * scale
K = 20000
u = [acb(0) for _ in range(3)]
for k in range(-K, K+1):
    m = 1 if k == 0 else int((1 - tau*k).ceil().unique_fmpz())
    x = m + tau*k
    if (m,k) == (0,1) or x > tau:
        continue
    assert (k == 0 or x > 1) and x < tau
    y = m - k/tau
    N = m*m + m*k - k*k
    z = acb(0,w*(c*y*y).log()).exp()
    u[0] += arb(1)/(N*N)
    u[1] += z/(N*N)
    u[2] += z*z/(N*N)
assert mass > u[0].real and mass < u[0].real + arb(1)/(2*K)
# The omitted absolute mass is known from the elementary Euler product.
eta = (mass - u[0].real).upper()
coeff = [acb(mean)]
for j in (1,2):
    val = scale*acb(1,-j*w).gamma()*u[j]
    err = (scale*abs(acb(1,-j*w).gamma())*eta).upper()
    coeff.append(val+acb(arb(0,err),arb(0,err)))
print('Period and angular frequency', L,w)
print('Orbit mass, omitted part',mass,eta)
print('Fourier coefficients',coeff)
# For j>=3 use |Gamma(1-ijw)| = sqrt(pi*j*w/sinh(pi*j*w)).
# Absolute tail for up to two derivatives with respect to the angle w*log(v).
ratio = (arb(4)/3)**3 * (-pi*w/2).exp()
assert ratio < arb('0.001')
rem = [2*scale*mass*abs(acb(1,-3*w).gamma()) * 3**j/(1-ratio) for j in range(3)]
print('Absolute tails on modes |j|>=3, derivative orders 0,1,2',rem)
assert rem[0] < arb('3e-13')
A = 2*abs(coeff[1])
B = 2*abs(coeff[2])
assert 2*B+rem[1] < A/1000 and 4*B+rem[2] < A/1000
assert A > arb('0.000044') and A < arb('0.000045')
assert mean > arb('.12391316') and mean < arb('.12391317')
assert B+rem[0] < arb('2.5e-9')
for v in ['1','1.2','1.4','1.6','1.8','2','2.2','2.4']:
    z = acb(0,w*arb(v).log()).exp()
    p = mean+2*(coeff[1]*z+coeff[2]*z*z).real+arb(0,rem[0].upper())
    print(v, p, 'total',p+arb(3)/200)
    if v == '1.2':
        assert arb('0.12386920') < p < arb('0.12386922')
    if v == '1.8':
        assert arb('0.12395528') < p < arb('0.12395530')
print('Range guaranteed by the first harmonic up to second and higher modes')
print(mean - A+arb(0,(B+rem[0]).upper()),mean+A+arb(0,(B+rem[0]).upper()))
print('All interval checks passed.')
