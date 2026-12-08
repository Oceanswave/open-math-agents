from itertools import count,product
from math import gcd,isqrt,prod
from pathlib import Path
import re


def local_roots(p,e):
    for base in count(2):
        r=pow(base,(p-1)//8,p)
        if pow(r,4,p)==p-1:
            break
    m=p
    for _ in range(1,e):
        slope=pow(4*r**3,-1,p)
        r+=m*(-((r**4+1)//m)*slope%p)
        m*=p
    roots={r,-r%m,pow(r,3,m),-pow(r,3,m)%m}
    assert len(roots)==4 and all(pow(v,4,m)==m-1 for v in roots)
    return roots


def prime(n):
    return n>=2 and (n==2 or n%2!=0 and all(n%d for d in range(3,isqrt(n)+1,2)))


def check():
    data=((17,3),(73993169,2),(338837713,2))
    mods=[p**e for p,e in data]
    M=prod(mods)
    t=858813503643924871898517336921121
    factors=[35281,1738609,172381897,81220264445017]
    assert all(prime(p) for p in factors+[p for p,_ in data])
    assert prod(factors)==t and len(set(factors))==len(factors) and gcd(t,M)==1
    H=isqrt(isqrt(t*M))
    assert H==226935841296524603 and H**4<=t*M<(H+1)**4
    block=Path(__file__).with_name('MinimumMultiplierDirections.lean').read_text().split('def shortDirections:')[1].split('def classified')[0]
    directions=[tuple(map(int,w)) for w in re.findall(r'\((\d+),(\d+)\)',block)]
    assert len(directions)==len(set(directions))==28
    for a,c in directions:
        assert a>0 and c>0 and H*(a+c)<M
    roots=set()
    small=set()
    for row in product(*(local_roots(p,e) for p,e in data)):
        r=sum((M//m)*pow(M//m,-1,m)*v for m,v in zip(mods,row))%M
        roots.add(r)
        aligned=[(a,c) for a,c in directions if (a-r*c)%M==0 or (a+r*c)%M==0]
        assert aligned
        for a,c in aligned:
            g=gcd(a,c)
            x,y=sorted((a//g,c//g))
            n=x**4+y**4
            if n<=M*t:
                small.add((x,y,n))
    assert len(roots)==64
    assert small=={(427511122,1322049209,M),(201265570107674,226935841296489503,M*t)}
    print('64 independently lifted CRT roots, 28 oriented directions, two unordered representations in the closed interval, and four distinct prime factors verified.')


if __name__=='__main__':
    check()

