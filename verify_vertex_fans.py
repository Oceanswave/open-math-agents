"""Reconstruct adjacent Farey fractions and verify the estimates used for one-sided roots."""
from fractions import Fraction
from math import gcd
from functools import lru_cache

@lru_cache(maxsize=16)
def row(depth):
    vertices=[(0,1),(1,1)]
    for _ in range(depth):
        child=[vertices[0]]
        for (a,b),(c,d) in zip(vertices,vertices[1:]):
            child.extend(((a+c,b+d),(c,d)))
        vertices=child
    return vertices

checks=0
for n in range(1,13):
    mesh=row(n)
    for j in range(1,1<<n,2):
        (a,b),(p,q),(c,d)=mesh[j-1:j+2]
        assert q==b+d and gcd(p,q)==1 and q>=n+1
        for t in (0,1,2,4,8,16,q.bit_length()+1):
            left=Fraction(a+t*p,b+t*q)
            center=Fraction(p,q)
            right=Fraction(c+t*p,d+t*q)
            assert center-left==Fraction(1,q*(b+t*q))
            assert right-center==Fraction(1,q*(d+t*q))
            assert min(center-left,right-center)>=Fraction(1,q*q*(t+1))
            if t<=4 and n+t<=12:
                nextmesh=row(n+t)
                k=j<<t
                assert [left,center,right]==[Fraction(*nextmesh[i]) for i in (k-1,k,k+1)]
            checks+=1
print(f'{checks:,} rational fan bounds checked.')


stages=0
for n in range(1,13):
    vertices=row(n)
    for j in range(1,1<<n,2):
        p,q=vertices[j]
        delta=abs(Fraction(j,1<<n)-Fraction(p,q))
        assert (delta<Fraction(1,8*q**3))==(8*q*q*abs(q*j-(1<<n)*p)<1<<n)
        for h in (0,1,2,5,10,24,64):
            t=(h+5)*q+4
            assert q*q*(t+1)<=8*q**(h+3)
            assert n+t>3+n*(h+4) and 2*q<=1<<t
            stages+=1
print(f'{stages:,} orbit amplification bounds checked.')
