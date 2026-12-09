"""Check each covering interval with integer arithmetic and recover the common rational probe."""
from fractions import Fraction as F
from rational_barrier_search import barrier

def replay(a,b,u,v):
    stack=[(0,1,1,1,0,1,0)]
    visited=depth=0
    while stack:
        p,q,r,s,j,m,h=stack.pop()
        visited+=1;depth=max(depth,h)
        assert q*r-p*s==1 and 0<=j<m and m==1<<h
        if r*b*v*m<=a*s*v*m+u*b*j*s:continue
        assert h<92
        stack.extend([(p,q,p+r,q+s,2*j,m*2,h+1),(p+r,q+s,r,s,2*j+1,m*2,h+1)])
    return visited,depth

def vertex(j,n):
    p,q,r,s=0,1,1,1
    for h in reversed(range(n)):
        if j>>h&1:p,q=p+r,q+s
        else:r,s=p+r,q+s
    return F(p,q)
x=F(1568319,9180239);y=F(2234491372561,1<<46)
assert vertex(2234491372561,46)==x
for a,b,L,U,n in [(242,1967,1505522406331,1505522406333,371),(49,400,1522213039880,1522213039882,365)]:
    v=10**12
    assert replay(a,b,U,v)==(n,45)
    assert (x-F(a,b))/y>F(L,v)
    best,count=barrier(F(a,b),F(1,2**40))
    assert best[1:]==(x.numerator,x.denominator,46,y.numerator)
    print(f'{a}/{b}: {n} tree nodes, maximum depth 45, certified mass interval [{L}/{v}, {U}/{v}].')
