"""Exact integer-endpoint controls. Run with Python's standard library."""
from fractions import Fraction as Q
from itertools import product

def gate(t):
    return max(0, min(1, 2-2*t))

def check():
    marks = [Q(0), Q(1,2**80), Q(3,2**64), Q(1,4), Q(3,4), Q(1), Q(4)]
    scales = [2**j for j in range(84)]
    tests = endpoint = 0
    for b in marks:
        small = sum(gate(s*b)*s for s in scales)
        large = sum((1-gate(s*b))*Q(1,s) for s in scales)
        assert b*small <= 2 and large <= 4*b
        for p in (2,3,4,5,7,10,16):
            for k, a in product(range(1,p), marks):
                m = p-k
                # Main normalized remainder and terminal word, respectively.
                cost = b**k*(2*a**(m-1)*large + a**(m+1)*small)
                assert cost <= 10*(b**p+a**p)
                assert small*b**k*a**m <= 2*max(a,b)**(p-1)
                tests += 1
                endpoint += (m==1)
    assert sum(scales) > 10  # removing the gate fails at b=a=1
    print(tests, 'exact gate cases, including',endpoint,'with m=1')

    # Path with closed degree 3. A repeated vertex term of degree four.
    # A parent-only gate preserves independence. A gate on the whole
    # deleted neighborhood can correlate with the undeleted variable.
    vals = [(u,v,Q(1,2)*prob) for u in (-1,1) for v,prob in ((-1,Q(2,3)),(2,Q(1,3)))]
    marks = [(Q(u,16),Q((1+u)*v,16),Q(v,16),prob) for u,v,prob in vals]
    assert all(sum(row[j]*row[3] for row in marks)==0 for j in range(3))
    remote = sum((16*x)**4*gate(4*(abs(x)+abs(y)))*(16*z)*prob for x,y,z,prob in marks)
    assert remote == -Q(1,6)
    assert sum((16*x)**4*(16*z)*prob for x,y,z,prob in marks)==0
    print('Neighborhood gate covariance',remote,'versus zero for the support gate')

    # At every fixed normalized radius, compare the extraction identity
    # as a formal power series through four orders past the extracted term.
    from math import factorial
    cnt = mutant = 0
    for n,t,y,w in product(range(6), [Q(0),Q(1,2),Q(5,8),Q(3,4),Q(1),Q(3)],
                           [Q(-3,4),Q(2)], [Q(-1,4),Q(0),Q(3)]):
        g = gate(t)
        for r in range(n+6):
            def term(j):
                return (-w)**j*y**(r-j)/factorial(j)/factorial(r-j) if r>=j else Q(0)
            def rem(k):
                return sum(term(j) for j in range(k+1)) - (y-w)**r/factorial(r)
            mix = (1-g)*rem(n)+g*rem(n+1)
            assert rem(n)==mix-g*term(n+1)
            mutant += rem(n)!=mix+g*term(n+1)
            cnt += 1
    assert mutant>0
    print(cnt,'coefficient identities,',mutant,'detect an inverted extraction sign')
    # Exact random gates and repeated letters on a three-vertex path.
    # X0=V/16, X1=(1+U)V/16, X2=U/16. Indices 0 and 2 are independent.
    # Choose the p-th powers of the old marks so that the radius is rational.
    # Evaluate the identity for every old degree k and through degree m+3.
    from math import prod
    checks = sensitive = 0
    for p in (3,4,5,6):
        pts = [(Q(v,16),Q((1+u)*v,16),Q(u,16),prob) for u,v,prob in vals]
        radius = [Q(3,4) if x<0 else Q(7,8) for x,_,_,_ in pts]
        def avg(f):
            return sum(pt[3]*value for pt,value in zip(pts,f))
        mu = avg(b**p for b in radius)/2
        ap = [b**p-mu for b in radius]
        assert avg(ap)==mu and all((3*abs(pt[0]))**p <= a for pt,a in zip(pts,ap))
        gs = [gate(b) for b in radius]
        assert len(set(gs))==2
        for k in range(1,p):
            m = p-k
            H = [x**k for x,_,_,_ in pts]
            hc = [x-avg(H) for x in H]
            # Ungated remainder of order m-1 minus the blended remainder
            # equals the gated degree-m term against the full exponential.
            for r in range(m,m+4):
                def diff(pt):
                    x,y,z,_ = pt
                    return (-1)**(m+1)*(x+y)**m*(x+y+z)**(r-m)/factorial(m)/factorial(r-m)
                expected = avg(g*h*diff(pt) for pt,g,h in zip(pts,gs,hc))
                coefficient = residual = Q(0)
                for word in product((0,1), repeat=m):
                    Z = [g*h*(-1)**(m+1)*prod(pt[j] for j in word)/factorial(m)
                         for pt,g,h in zip(pts,gs,hc)]
                    # The outside is zero unless every new letter is 0.
                    d = r-m
                    full = [(x+y+z)**d/factorial(d) for x,y,z,_ in pts]
                    outer = [(0 if 1 in word else z)**d/Q(factorial(d)) for _,_,z,_ in pts]
                    coefficient += avg(Z)*avg(full)
                    residual += avg((z-avg(Z))*(f-o) for z,f,o in zip(Z,full,outer))
                assert expected == coefficient + residual
                sensitive += expected != coefficient
                checks += 1
    assert sensitive>0
    print(checks,'random gate identities,',sensitive,'detect dropping the centered residual')
if __name__ == '__main__':
    check()
