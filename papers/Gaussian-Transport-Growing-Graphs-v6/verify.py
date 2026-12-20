"""Finite rational checks for sections 3, 5 and 8. Only the Python stdlib is used."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
import json, sys

def require(test):
    if not test:
        raise ValueError('arithmetic check failed')

def cliques():
    out = []
    for D in (1, 2, 3, 8, 24, 100):
        for remainder in sorted({0, D-1}):
            n = D**3 * 2**14 + remainder
            N = n//D
            f, e = Q(N*D,n), Q(D**3,n)
            v2 = f*e
            prob = 1/(N*v2)
            require(0 < prob <= 1 and N*prob*v2 == 1)
            require(N*prob*v2**2 == f*e and N*v2 == (f*D)**2)
            record = dict(n=n, D=D, N=N, lattice_v2=v2, active_probability=prob)
            if D > 1:
                a = 16
                xi = Q(9,10)*(1-Q(1,D**2))
                rho = xi*f*e/(N*a**4)
                b2 = (Q(1,N)-rho*a*a)/(1-rho)
                require(0 < rho < 1 and 0 < b2 < 1)
                require(N*(rho*a*a+(1-rho)*b2) == 1)
                moment = (rho*a**4 + (1-rho)*b2**2)*Q(n*n,D**4)
                require(moment <= 1)
                record.update(rare_a=a, rare_probability=rho, ordinary_b2=b2,
                              vertex_fourth_moment=moment)
            out.append(record)
    return out

def paths():
    count = 0
    for n in range(1,7):
        for v in product([0,Q(1,10),1,7,103], repeat=n):
            h = [4**i for i in range(n)]
            length = sum(a*b for a,b in zip(h,v))
            for q in (1,2,3):
                require(length**q <= 2**q*sum(a**q*(1+b**(2*q)) for a,b in zip(h,v)))
                count += 1
    return count

def expansion():
    # Path with edge seeds A,B,C. Large adjacent cancellations leave a small sum.
    points = list(product((-1,1), repeat=3))
    weights = [Q(1,8) for _ in points]
    def mean(h):
        return sum(a*b for a,b in zip(weights,h))
    def mul(g,h):
        return tuple(a*b for a,b in zip(g,h))
    reports = []
    for scale in [1,1000,1000000]:
        rows = [(scale*a, -scale*a+b+a*b, -b+c+b*c, -c+2*c)
                for a,b,c in points]
        X = list(zip(*rows))
        Y = tuple(map(sum,rows))
        require(all(mean(h)==0 for h in X))
        # Polynomial coefficients for real exponential t, retaining k <= 6.
        coeff = [Q(0)]*6
        def visit(I,H,k,factor):
            coeff[k-1] += factor*mean(H)
            if k == 6:
                return
            centered = tuple(z-mean(H) for z in H)
            near = [i for i in range(4) if any(abs(i-j)<=1 for j in I)]
            for j in range(1,7-k):
                for js in product(near,repeat=j):
                    g = centered
                    for i in js:
                        g = mul(g,X[i])
                    visit(I+js,g,k+j,factor*Q((-1)**(j+1),factorial(j)))
        for i in range(4):
            visit((i,),X[i],1,Q(1))
        series = [mean(tuple(y**k for y in Y))/factorial(k) for k in range(7)]
        for k in range(6):
            require((k+1)*series[k+1] == sum(coeff[j]*series[k-j] for j in range(k+1)))
        reports.append(dict(scale=scale, variance_sum=mean(mul(Y,Y)),
                            sum_variances=sum(mean(mul(h,h)) for h in X),
                            log_derivative=coeff))
    require(reports[0]['log_derivative']==reports[-1]['log_derivative'])
    return reports

def integer_scales():
    # Normalized pieces of Lemma 4 before the graph summation. A ratio
    # of 2**80 and exact dyadic equalities stress the two cutoffs.
    from math import prod
    marks = [Q(0), Q(1,2**80), Q(1,2**17), Q(1,4), Q(1,3), Q(1), Q(2)]
    scales = [2**i for i in range(84)]
    tests = dict(large=0, crossing=0, small=0)
    # Evaluate a complete finite sum without floating-point exponentiation.
    for p in (3,4,5,7,10):
        for i,j,k in product(range(len(marks)),repeat=3):
            old = [marks[i],marks[j]] + [marks[(i+j)%len(marks)]]*(p-3)
            b = max(old)
            a = marks[k]
            h = prod(old)
            large = h * sum((Q(1,s) for s in scales if s*b>1),Q(0))
            require(large <= 2*sum(z**p for z in old))
            tests['large'] += 1
            crossed = h*a*sum(1 for s in scales if s*b<=1<s*a)
            require(crossed <= 2*a**p)
            tests['crossing'] += 1
            z = marks[(i+2*j+k)%len(marks)]
            clipped = old+[z]
            small = prod(clipped)*a*sum(s for s in scales if s*max(clipped)<=1)
            require(small <= 2*(sum(t**p for t in clipped)+a**p))
            tests['small'] += 1
    return dict(counts=tests, maximum_exponent=83, marks=marks)

def graph_weights():
    # Enumerate assignments for a branching tree and a path. Selected
    # vertices may repeat, including adjacent equal labels.
    from math import prod
    tests = 0
    for adj in [[{0,1,2,3},{1,0},{2,0},{3,0}],
                [{0,1},{0,1,2},{1,2,3},{2,3}],
                [{0,1,2,3} for _ in range(4)]]:
        for w in [[Q(1,max(map(len,adj)))]*4,[Q(1,8),Q(1,3),Q(1,4),Q(1,6)]]:
            require(all(sum(w[j] for j in N)<=1 for N in adj))
            for parents in [(0,0,1,1),(0,1,2,3)]:
                for n in range(1,6):
                    masses = [[Q(0) for _ in w] for _ in range(n)]
                    for row in product(range(4),repeat=n):
                        if any(row[t+1] not in adj[row[parents[t]]] for t in range(n-1)):
                            continue
                        mass=prod(w[i] for i in row)
                        for i,j in enumerate(row):
                            masses[i][j] += mass
                    for marginal in masses:
                        for value,cap in zip(marginal,w):
                            require(value<=cap)
                            tests += 1
    return tests

def internal_residuals():
    # Test the collected residuals at orders beyond the truncation.
    # Three observations share two independent seeds only along a path.
    from math import prod
    points = list(product([-1,1],repeat=2))
    t = 31
    X = [(t*a, -t*a + 3*a*b + 2*b, b) for a,b in points]
    Y = tuple(map(sum,X))
    def avg(values):
        return sum(values)*Q(1,len(points))
    def weight(h,k):
        return avg(z*y**k for z,y in zip(h,Y))/factorial(k)
    output=[]
    for root in range(3):
        for depth in range(5):
            H = tuple(row[root] for row in X)
            limit = depth+4
            main = [Q(0)]*(limit+1)
            rem = [Q(0)]*(limit+1)
            root_rem = [Q(0)]*(limit+1)
            count = 0
            def recurse(support,h,n):
                nonlocal count
                count += 1
                shift = depth-n
                near = [i for i in range(3) if any(abs(i-k)<=1 for k in support)]
                W = tuple(sum(row[i] for i in near) for row in X)
                m = avg(h)
                center = [z-m for z in h]
                main[shift] += m
                for l in range(n+1,limit-shift+1):
                    # R_n(w) = minus the omitted tail of exp(-w).
                    for k in range(limit-shift-l+1):
                        z = -weight([c*(-w)**l for c,w in zip(center,W)],k)/factorial(l)
                        rem[shift+l+k] += z
                        if shift==0:
                            root_rem[l+k] += z
                for j in range(1,n+1):
                    for word in product(near,repeat=j):
                        child=tuple(-c*prod(-row[i] for i in word)/factorial(j)
                                    for c,row in zip(center,X))
                        recurse(support.union(word),child,n-j)
            recurse({root},H,depth)
            for k in range(limit+1):
                expected=weight(H,k)
                collected=sum(main[j]*weight([1]*len(X),k-j) for j in range(k+1))
                require(expected==collected+rem[k])
                if k<=depth:
                    require(rem[k]==0)
            output.append(dict(root=root,depth=depth,nodes=count,
                first_four_residual_coeffs=rem[depth+1:],
                internal_terms_matter=rem!=root_rem))
    require(any(r['internal_terms_matter'] for r in output))
    return output

report = dict(internal=internal_residuals(),scales=integer_scales(), marginal_checks=graph_weights(), cliques=cliques(), path_checks=paths(), cancellation=expansion())
result = json.dumps(report,indent=2,sort_keys=True,default=str)+'\n'
file = Path(__file__).with_name('certificates.json')
if sys.argv[1:] == ['--generate']:
    file.write_text(result,encoding='utf8')
elif sys.argv[1:]:
    raise SystemExit('Usage: python verify.py [--generate]')
require(result == file.read_text(encoding='utf8'))
print(len(report['cliques']),'clique rows,',report['path_checks'],'path inequalities,',
      len(report['cancellation']),'exact local expansions through order six passed.')

print(sum(report['scales']['counts'].values()),'integer scale checks and',report['marginal_checks'],'graph marginal checks passed.')

print('Checked',len(report['internal']),'full expansions including internal residuals.',sum(r['internal_terms_matter'] for r in report['internal']),'would fail using only the root residual.')
