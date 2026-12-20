from golden import arb, acb, coeff, w, rem, ratio, mass, scale, pi, tau
import math
def mult(j):
    u=acb(0,2*j*w)
    return (6-u)*(5-u)*(4-u)/120
m1=2*abs(mult(1)*coeff[1])
m2=2*abs(mult(2)*coeff[2])
# Same geometric argument as in golden.py with multiplier degree 3
bound=2*scale*mass*abs(acb(1,-3*w).gamma())*abs(mult(3))/(1-(arb(4)/3)**4*(-pi*w/2).exp())
assert bound < arb('1e-10')
threshold=coeff[0].real+m1+arb(0,(m2+bound).upper())
print('First amplitude, second amplitude, higher tail',m1,m2,bound)
print('Admissibility threshold bracket',threshold.lower(),threshold.upper())
z1=mult(1)*coeff[1]; z2=mult(2)*coeff[2]
phase=z1.conjugate()/abs(z1)
test=coeff[0].real+m1+2*(z2*phase**2).real
# Difference of the second harmonic is at most 2*m2 times chord length.
lower=test.lower()-bound
upper=test.upper()+2*m2**2/m1+bound
print('Refined lower and upper',lower,upper)
assert lower>arb('0.12493185') and upper<arb('0.12493189')
assert 4<3+2*tau**4<36

# A proposed value above the arithmetic maximum but below admissibility.
upperP=coeff[0].real+2*abs(coeff[1])+2*abs(coeff[2])+rem[0]
assert upperP<arb('0.124')<arb('0.1245')<lower
assert upper<arb('0.125')
print('The constant 0.1245 fails despite nonnegative residual. 0.125 passes.')
