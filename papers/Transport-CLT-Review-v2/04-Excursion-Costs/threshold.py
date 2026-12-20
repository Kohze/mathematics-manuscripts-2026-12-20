"""Ball-arithmetic checks for the threshold proof. See escape.py for the other certificate."""
from flint import arb as A, ctx
from escape import L, phi, Phi
from importlib.metadata import version

ctx.prec=160
B=L(A(1),A(1))
assert B>A(297)/1000 and B<A(298)/1000
assert 2*phi(A(1))/3<A(162)/1000
assert phi(A(1))>A(24)/100 and phi(A(6)/5)>A(19)/100
assert (A(8)/5)**(A(5)/3) < A(11)/5

def tp(p):
    return p/(2*(p-1).sqrt())

def jump(p):
    return (p-1)*(p/(2*(p-1)))**p

def gap(t,q,j):
    return L(1+(j-1)*(t/j)**q,A(1))-B*t

def optgap(p):
    q=p-2
    u=q/(q-1)
    j=int(u.floor().unique_fmpz())
    x,y=[gap(tp(p),q,n) for n in (j,j+1)]
    assert x>y or x<y
    return x if x>y else y

print("python-flint",version("python-flint"),"at",ctx.prec,"bits")
print("B1",B)
assert L(A(13)/5,A(1)) < (A(8)/5)*B
assert gap(A(29)/20,A(4)/3,4)<0
assert gap(A(8)/5,A(4)/3,4)<0
assert A(10)/(A(11)**(A(11)/10)) < A(72)/100
assert L(A(172)/100,A(1)/2)<B
assert L(A(26)/10,A(1))-L(A(26)/10,A(55)/100)>A(39)/1000
assert tp(A(31)/10)<A(107)/100
assert (A(16)/10)**(A(11)/10)<A(17)/10
m=2*Phi(A(2))-1
assert B-m/4+(m-10*phi(A(2)))/18>A(8)/100
assert (A(1)/7)**(A(7)/10)>A(1)/4
assert (A(19)/10).sqrt().exp()<4
assert jump(A(10)/3)>(A(4)/5)**(A(4)/3)
assert jump(A(11)/3)>A(67)/100>(A(29)/40)**(A(4)/3)
assert 4*9*jump(A(5))/(A(95)/100*(1+A(95)/900)**2*7)<A(17)/10
assert A(2)/3+(A(5)/8).log()+A(38)/270-A(2).log()<0
assert 4*A(8)**2/(A(95)/100*(2**8-1))<A(11)/10
assert 1+A(95)/900<tp(A(5))
assert 2*phi(A(1))/3*(A(7)/100+(A(16)/10)**(A(11)/10)/50) < A(18)/1000
print("Secant, slope, branch and large-order bounds passed")
assert optgap(A(11)/3)<0
assert optgap(A(18)/5)>0
for k in (1581686002,1581686003):
    t=A(k)/10**9
    h=L(1+t,A(1))-B*t
    print("Cubic crossing",k,"/ 10^9, difference",h)
    assert h>0 if k==1581686002 else h<0
for k in (3642492475,3642492476):
    p=A(k)/10**9
    h=optgap(p)
    print("Order crossing",k,"/ 10^9, difference",h)
    assert h>0 if k==3642492475 else h<0
# Rounded values in the table are checked by signs on the actual winning branch.
def cost(x,q):
    b=jump(q+2)
    if x>=tp(q+2):return x**q
    assert x>1 and x<tp(q+2)
    return b*(x+(x*x-1).sqrt())**q/x**2

def rounded(x,n):
    assert abs(x-A(n)/1000000)<A(1)/2000000

for q, j, btab, stab, ctab in [
    (A(3)/2,3,801411,1145410,1145410),
    (A(2),2,769800,1067497,1154701),
    (A(3),2,725248,891909,1250000),
    (A(4),2,694975,774691,1341641),
    (A(6),2,655842,674721,1511858),
    (A(8),2,631233,636041,1666667)]:
    p=q+2
    xp=tp(p)
    rounded(jump(p)**(1/q),btab)
    M=(j-1)/cost(A(j),q)
    def score(y):
        return L(1+M*(y**q if y is xp else cost(y,q)),A(1))-B*y
    if score(xp)>0:
        l=xp
        u=A(29)/20
    else:
        assert score(xp)<0
        l=A(1)+A(1)/10**9
        u=xp if q<3 else A(1)+A(95)/(100*q**2)
    assert score(l)>0 and score(u)<0
    for _ in range(70):
        m=(l+u)/2
        if score(m)>0:l=m
        else:
            assert score(m)<0
            u=m
    for bound in (l,u):
        t=cost(bound,q)**(1/q)
        rounded(t,stab)
        rounded(t if t>xp else xp,ctab)
    print("q, switch",q, (cost(l,q)**(1/q)).union(cost(u,q)**(1/q)))
for v in [4295798071,4295798072]:
    q=A(v)/10**9
    test=q**3-2*(q+2)**2
    assert test<0 if v==4295798071 else test>0
print("Dense-envelope crossing 4.295798071 < q0 < 4.295798072")
print("Threshold signs, rounded switch table and auxiliary inequalities passed.")
