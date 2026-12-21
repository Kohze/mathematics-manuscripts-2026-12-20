"""Exact interval proof for the five-atom law. No third-party packages."""
from fractions import Fraction as Q


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


class Box:
    """Closed intervals with rational endpoints. Only polynomial operations are used."""

    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        check(self.lo <= self.hi, 'interval order')

    def __add__(self, b):
        if not isinstance(b, Box):
            b = Box(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, Box):
            b = Box(b)
        ends = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def bound(self):
        return max(abs(self.lo), abs(self.hi))


D = range(4)


class Jet:
    """Value and four partial derivatives on the same input cube."""

    def __init__(self, value, grad=None):
        self.val = value if isinstance(value, Box) else Box(value)
        self.grad = [Box(0) for _ in D] if grad is None else list(grad)

    def __add__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(self.val+b.val, (self.grad[j]+b.grad[j] for j in D))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.val, (-x for x in self.grad))

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(self.val*b.val,
                   (self.val*b.grad[j]+self.grad[j]*b.val for j in D))

    __rmul__ = __mul__

    def __pow__(self, k):
        check(isinstance(k, int) and k >= 0, 'power')
        v = Jet(1)
        for _ in range(k):
            v = v*self
        return v


rho0 = Q('1.3247179572447460259609088544780973407344')
rho1 = rho0 + Q(1, 10**40)
check(1 < rho0 < rho1 and rho0**3-rho0 < 1 < rho1**3-rho1, 'plastic root')
center = [Q(t) for t in ('.202181881531413958', '.080522624771727072',
                          '.140173865576596807', '.030648228542184191')]
radius = Q(1, 10**15)
check(min(center) > radius and sum(center)+4*radius < 1, 'open simplex')


def equations(rad, root):
    r = Jet(root)
    g = r*r-1  # 1/r
    x, y, h, t = [Jet(Box(c-rad, c+rad), (Box(int(i == j)) for j in D))
                  for i, c in enumerate(center)]
    p = [1-x-y-h-t, x, y, h, t]
    a = [Jet(0), r*r, r, g, -r*r]
    mu = sum(u*v for u, v in zip(p, a))

    def moment(j):
        return sum(u*(v-mu)**j for u, v in zip(p, a))

    # Covariance of the integer lift 0, e1, e2, e3, -e1.
    mean = [x-t, y, h]
    diag = [x+t, y, h]
    T = range(3)
    cov = [[int(i == j)*diag[i]-mean[i]*mean[j] for j in T] for i in T]

    def cofactor(i, j):
        b, c = [l for l in T if l != i]
        u, v = [l for l in T if l != j]
        return (-1)**(i+j)*(cov[b][u]*cov[c][v]-cov[b][v]*cov[c][u])

    adj = [[cofactor(j, i) for j in T] for i in T]

    def form(b, c):
        return sum(b[i]*adj[i][j]*c[j] for i in T for j in T)

    # In the basis (1,s), s^2 = -g - r*s.
    b = [-g, Jet(0), 1+g]
    c = [-r, Jet(1), r]
    d = form(c, c)
    return [moment(3), moment(4)-3*moment(2)**2,
            form(b, b)-g*d, 2*form(b, c)-r*d]


def inverse(mat):
    a = [list(row)+[Q(i == j) for j in D] for i, row in enumerate(mat)]
    for j in D:
        k = next(i for i in D if i >= j and a[i][j])
        a[k], a[j] = a[j], a[k]
        a[j] = [t/a[j][j] for t in a[j]]
        for i in D:
            if i != j:
                a[i] = [u-a[i][j]*v for u, v in zip(a[i], a[j])]
    check(all(a[i][j] == (i == j) for i in D for j in D), 'inverse')
    return [row[4:] for row in a]


base = equations(0, rho0)
B = inverse([[f.grad[j].lo for j in D] for f in base])
f0 = equations(0, Box(rho0, rho1))
fbox = equations(radius, Box(rho0, rho1))
step = max(sum(B[i][k]*f0[k].val for k in D).bound() for i in D)
lip = max(sum((int(i == j)-sum(B[i][k]*fbox[k].grad[j] for k in D)).bound()
              for j in D) for i in D)

check(step < Q(1, 10**18) and lip < Q(1, 10**9), 'claimed estimates')
check(step + lip*radius < radius and lip < 1, 'strict contraction')
print('Plastic root isolated in a rational interval of length 10^-40.')
print('All five weights are strictly positive in the cube.')
print('The independent weights in order are p1, p2, p3, p4.')
for i, c in enumerate(center, 1):
    print('p%d in [%s, %s]' % (i, c-radius, c+radius))
print('The remaining weight is 1 minus their sum.')
print('Preconditioned center residual < 10^-18.')
print('Infinity operator norm of the iteration derivative < 10^-9.')
print('The cube of radius 10^-15 maps strictly into itself.')
print('Unique zero in this cube, with invertible Jacobian.')
