from collections import Counter
from fractions import Fraction
from math import isqrt, prod

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def multiples_pairs(m):
    counts=Counter(pow(x,4,m) for x in range(m))
    return sum(count*counts[-v%m] for v,count in counts.items())

def good(p):
    return p**4-4*p*(p-1)**2

def powerful(n):
    if n==0: return False
    d=2
    while d*d<=n:
        if n%d==0:
            if n%(d*d): return False
            while n%d==0: n//=d
        d+=1
    return n==1

primes=[p for p in range(2,1000) if p%8==1 and prime(p)]
for p in primes:
    single=p*p*multiples_pairs(p)-multiples_pairs(p*p)
    assert single==4*p*(p-1)**2
    assert Fraction(good(p),p**4)*(1+Fraction(1,p))<=1
for j in range(len(primes)+1):
    ps=primes[:j]
    assert prod(Fraction(good(p),p**4) for p in ps)*(1+sum(Fraction(1,p) for p in ps))<=1
p=17
for H in (p*p,p*p+1,650):
    counts=[0]*(p*p)
    for x in range(H): counts[pow(x,4,p*p)]+=1
    at_most_one=sum(a*b for v,a in enumerate(counts) if a for w,b in enumerate(counts) if b and (v+w)%p==0 and (v+w)%(p*p)!=0)
    passes=H*H-at_most_one
    assert passes<=((H+p*p-1)//(p*p))**2*good(p)
for x in range(70):
    for y in range(70):
        n=x**4+y**4
        if powerful(n):
            assert all(n%p or n%(p*p)==0 for p in primes)
print(f'Checked all {len(primes)} split primes below 1000, three finite boxes and 4,900 individual pairs.')

