"""Check the finite mean against residue enumeration and all-prime recurrences."""
from fractions import Fraction as F
from math import isqrt

def direct(p,n):
    m=p**n
    total=0
    for x in range(m):
        for y in range(m):
            t=x**4+y**4
            for _ in range(n):
                if t%p:break
                total+=1
                t//=p
    return F(total,m*m)

def verify():
    primes=[p for p in range(2,200) if all(p%d for d in range(2,isqrt(p)+1))]+[73993169,338837713]
    boxes=0
    for p in primes:
        q=F(1,p)
        c=4*int(p%8==1)
        upper=F(5,3) if p==2 else (4+c*p)*q*q/(1-q*q)
        means=[F(0)]
        counts=[1]
        for n in range(1,81):
            roots=int(n==1) if p==2 else c
            primitive=roots*p**(n-1)*(p-1)
            count=primitive+(p**(2*(n-1)) if n<4 else p**6*counts[n-4])
            counts.append(count)
            means.append(means[-1]+F(count,p**(2*n)))
            assert means[-2]<=means[-1]<upper
            if n>=4:
                update=(5+means[n-4])/4 if p==2 else q*q*(4+means[n-4])+c*q*(1-q**n)
                assert means[n]==update
            if not n%4:
                h=n//4
                exact=F(5,3)*(1-F(1,4)**h) if p==2 else (1-q**(2*h))*(4*q*q+c*q-c*q**(2*h+3))/(1-q*q)
                assert means[n]==exact
            if p**n<=256:
                assert means[n]==direct(p,n)
                boxes+=1
    print(f'Checked 80 precisions for each of {len(primes)} primes and enumerated every pair in {boxes} residue boxes.')

if __name__=='__main__':verify()

