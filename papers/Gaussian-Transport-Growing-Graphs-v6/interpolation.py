"""Exact-arithmetic controls for Appendix D. Uses only Python's standard library."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

def nodes(d, j):
    if not j:
        return [(Q(0),)*d]
    return [tuple(Q(a,j) for a in v)
            for v in product(range(j+1), repeat=d) if sum(v)==j]

def mon(a, x):
    return prod((x[i] for i in a),start=Q(1))

def samples(d,j):
    # Work with exact values on the simplex grid. Process all ordered words.
    grid=nodes(d,j)
    words=list(product(range(d), repeat=j))
    matrix=[[mon(a,x) for x in grid] for a in words]
    pivots=[]
    for row in matrix:
        v=row[:]
        for col,q in pivots:
            v=[y-v[col]*z for y,z in zip(v,q)]
        col=next((i for i,y in enumerate(v) if y),None)
        if col is not None:
            pivots.append((col,[y/v[col] for y in v]))
    assert len(pivots)==len(grid)==comb(j+d-1,j)
    assert all(sum(z*z for z in x)<=1 for x in grid)
    # Invert the evaluation matrix on distinct commutative monomials.
    idx=[i for i,a in enumerate(words) if a==tuple(sorted(a))]
    m=len(idx)
    rows=[matrix[i]+[Q(r==k) for k in range(m)] for r,i in enumerate(idx)]
    for k in range(m):
        pivot=next(r for r in range(k,m) if rows[r][k])
        rows[k],rows[pivot]=rows[pivot],rows[k]
        rows[k]=[z/rows[k][k] for z in rows[k]]
        for r in range(m):
            if k!=r:
                rows[r]=[a-rows[r][k]*b for a,b in zip(rows[r],rows[k])]
    def inverse_weights(x):
        z=[mon(words[i],x) for i in idx]
        return [sum(a*b for a,b in zip(row[m:],z)) for row in rows]
    return grid,words,inverse_weights

def extracted(x,j):
    # A two-dimensional path with three vertices and two independent signs.
    # Gating by a rational function of the support size alone isolates
    # the interpolation identity from all estimates for the cutoff.
    X=[[(u,u),(-u+v,u*v),(v,-v)] for u,v in product([-1,1],repeat=2)]
    phase=[[sum(a*b for a,b in zip(x,y)) for y in row] for row in X]
    def visit(I,H,n):
        avg=sum(H,Q(0))/4
        J=[a for a in range(3) if any(abs(a-b)<=1 for b in I)]
        result=Q(0)
        for r in range(1,n+2):
            for word in product(J, repeat=r):
                Z=[(h-avg)*(-1)**(r+1)*prod(row[i] for i in word)/factorial(r)
                   for h,row in zip(H,phase)]
                if r==n+1:
                    result+=Q(1,1+len(I))*sum(Z)/4
                else:
                    result+=visit(I.union(word),Z,n-r)
        return result
    return sum(visit({i},[row[i][0] for row in X],j-1) for i in range(3))

def run():
    count=bad=seen=nonzero=0
    for d,j in product((1,2,3),range(5)):
        grid,words,weights=samples(d,j)
        if d==2 and j:
            coeff=[extracted(site,j) for site in grid]
        for x in product((Q(-2),Q(0),Q(3,5)),repeat=d):
            w=weights(x)
            for a in words:
                assert mon(a,x)==sum(v*mon(a,e) for v,e in zip(w,grid))
                bad+=mon(a,x)!=sum(v*mon(a,e) for v,e in zip(w[1:],grid[1:]))
                count+=1
            if d==2 and j:
                actual=extracted(x,j)
                assert actual==sum(a*b for a,b in zip(w,coeff))
                nonzero+=actual!=0
                seen+=1
    assert bad>0 and nonzero>0
    print(count,'ordered monomial checks,',bad,'detect loss of one site')
    print(seen,'polynomial graph identities,',nonzero,'with nonzero coefficient')
if __name__=='__main__':
    run()
