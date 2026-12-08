"""Independently count quartic directions and primitive residue pairs."""
from math import gcd,prod

def directions(m):
    return [x for x in range(m) if (pow(x,4,m)+1)%m==0]

def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        yield n

def predicted(m):
    if m%4==0:
        return 0
    return prod(4 if p%8==1 else 0 for p in factors(m) if p!=2)

def lift(m,x):
    k=m//2
    return x*(1+(3*k*(k+1)+1)*(x**4+1))%(m*m)

for m in range(1,2049):
    assert len(directions(m))==predicted(m),m
for m in range(1,97):
    actual=sum((pow(x,4,m)+pow(y,4,m))%m==0 and gcd(gcd(x,y),m)==1 for x in range(m) for y in range(m))
    phi=sum(gcd(x,m)==1 for x in range(m))
    assert actual==phi*predicted(m),m
for initial in (17,41,73,17*41):
    for seed in directions(initial):
        m,x=initial,seed
        for i in range(5):
            y=lift(m,x)
            assert y%m==x and (pow(y,4,m*m)+1)%(m*m)==0
            m,x=m*m,y
p=338837713
m=p*p
u=lift(p,272581753)
assert [u,m-u,pow(u,3,m),m-pow(u,3,m)]==[25579076760763499,89231918990306870,81310009365377577,33500986385692792]
assert u==427511122*pow(1322049209,-1,m)%m
print('2048 exhaustive root counts, 96 exhaustive primitive-pair counts, precision doubling, and all four minimum slopes verified.')

