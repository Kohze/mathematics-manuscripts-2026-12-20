"""Rigorous Fourier and extremum enclosures. Tested with python-flint 0.9.0."""
from itertools import product
from flint import arb as R, arb_mat, ctx


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


ctx.prec = 416
pi = R.pi()
rho = ((R(9)+R(69).sqrt())/18).root(3) + ((R(9)-R(69).sqrt())/18).root(3)
require(rho > 1 and (rho**3-rho).contains(1), 'Cardano root')
length = rho.log()
omega = 2*pi/length
c = 2 / R(23).sqrt()
s, t = -rho/2, (1/rho-rho**2/4).sqrt()
C = arb_mat([[c, c*rho, c*rho*rho], [1, s, s*s-t*t], [0, t, 2*s*t]])
require(abs(C.det()).contains(1), 'normalization')
Ci = C.inv().transpose()
D = range(3)
N = 8


def matvec(M, i, j, k):
    return [M[l, 0]*i+M[l, 1]*j+M[l, 2]*k for l in D]


def err(digits):
    return R('0 +/- 1e-%d' % digits)


def ewald(u, split, shape=False):
    """The splitting point is split squared."""
    rt = u.sqrt()
    A = arb_mat([[split/u, 0, 0], [0, rt, 0], [0, 0, rt]])*C
    B = A.inv()
    for i in D:
        require(sum(B[i, j]**2 for j in D) < 2, 'direct row bound')
        require(sum(A[j, i]**2 for j in D) < 2*pi*pi, 'dual row bound')
    pref = 2*split*pi*pi.sqrt()
    val = pref-split**2
    c1, s1 = R(0), R(0)
    for i, j, k in product(range(-20, 21), repeat=3):
        if (i, j, k) <= (0, 0, 0):
            continue
        x, y, z = matvec(C, i, j, k)
        x /= u
        d = (split*x)**2+u*(y*y+z*z)
        if not d > 230:
            term = 2*(-d).exp()/(x*x)
            val += term
            if shape:
                c1 -= term*u*(y*y-z*z)
                s1 += term*u*(2*y*z)
        x, y, z = matvec(Ci, i, j, k)
        b = pi*abs(x)*u/split
        h = pi*pi*(y*y+z*z)/u
        if not h+b*b > 230:
            W = (-b*b).exp()-pi.sqrt()*b*b.erfc()
            term = 2*pref*(-h).exp()*W
            val += term
            if shape:
                c1 += term*pi*pi*(y*y-z*z)/u
                s1 -= term*pi*pi*(2*y*z)/u
    if shape:
        return ((c1+err(80))**2+(s1+err(80))**2).sqrt()
    # Covers both the exterior shells and the internal pruning.
    return val+err(82)


def get_samples():
    out = []
    for j in range(N):
        u = (length*j/N).exp()
        a = ewald(u, 3)
        b = ewald(u, 4)
        require(a.overlaps(b), 'second splitting point')
        print('sample', j, a.str(65), flush=True)
        out.append(a)
    return out


def coefficients(samples):
    A, B = [], []
    for j in range(4):
        # f(v) = A[0] + 2 sum (A[j] cos(jv) + B[j] sin(jv)).
        a = sum(x*(2*pi*i*j/N).cos() for i, x in enumerate(samples))/N
        b = sum(x*(2*pi*i*j/N).sin() for i, x in enumerate(samples))/N
        A.append(a)
        B.append(b)
        print('DFT', j, a.str(65), b.str(65), flush=True)
    return A, B



def enclose(A, B):
    # The paper proves |a_j| / a_0 <= G*j^(3/2)*q^(j-1), j>=1.
    G = (pi*omega*(1+omega**2)/(pi*omega).sinh()).sqrt()
    q = (-pi*omega/2).exp()
    require(G < R('1.6e-13') and q < R('6e-16'), 'gamma bound')

    def both(j, d):
        # A geometric bound on both signs for the d-th derivative.
        return 2*G*j**(2+d)*q**(j-1)/(1-2**(2+d)*q)

    require(0 < A[0] and A[0] < 46*(1-both(8, 0)), 'bootstrap mean')
    require(46*both(5, 0) < R('1e-68'), 'alias bound')
    A = [a+err(68) for a in A]
    B = [b+err(68) for b in B]
    require(46*both(4, 2) < R('1e-54'), 'series tail')
    require((A[1]**2+B[1]**2).sqrt() > R('6e-12'), 'first mode')
    require(46*both(2, 2) < R('1e-23'), 'higher modes')

    def ev(x, n):
        y = A[0] if n == 0 else R(0)
        for j in (1, 2, 3):
            y += 2*j**n*(A[j]*(j*x+n*pi/2).cos()+B[j]*(j*x+n*pi/2).sin())
        return y+err(54)

    def peak(offset, sign):
        y = R.atan2(B[1], A[1])+offset*pi
        for _ in range(3):
            y = (y-ev(y, 1)/ev(y, 2)).mid()
        eps = R('1e-40')
        require(sign*ev(y-eps, 1) > 0 and sign*ev(y+eps, 1) < 0,
                'oriented sign bracket')
        return (y+err(40))/(2*pi), ev(y+err(40), 0)

    maximum, high = peak(2, 1)
    minimum, low = peak(1, -1)
    require(minimum > 0 and maximum < 1 and minimum < maximum, 'phases')
    rel = (high-low)/A[0]
    require(R('5.63e-13') < rel and rel < R('5.64e-13'), 'relative range')
    for label, x, digs in [('mean', A[0], 59), ('minimum', low, 49),
                           ('maximum', high, 49), ('relative range', rel, 34),
                           ('phase of minimum', minimum, 34),
                           ('phase of maximum', maximum, 34),
                           ('Dedekind zeta at 2', 2*length*A[0]/23, 58)]:
        print(label, x.str(digs))

    for name, phase in [('low', minimum), ('high', maximum)]:
        u = (length*phase).exp()
        a = ewald(u, 3, shape=True)
        b = ewald(u, 4, shape=True)
        require(a.overlaps(b), 'shape derivative with second split')
        require(a > 0, 'nonzero shape derivative')
        print('slope magnitude at', name, a.str(27))


if __name__ == '__main__':
    enclose(*coefficients(get_samples()))
