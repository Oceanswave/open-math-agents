"""Compare the finite-field Euler product with the conductor-64 eta quotient."""
from itertools import product
from math import isqrt
from pathlib import Path
import json

def sieve(limit):
    primes=[]
    spf=[0]*(limit+1)
    for n in range(2,limit+1):
        if not spf[n]:
            primes.append(n)
            for j in range(n,limit+1,n):
                if not spf[j]:spf[j]=n
    return primes,spf

def coefficients(n):
    primes,spf=sieve(n)
    tables={}
    for p in primes:
        squares=[0]*p
        for y in range(p):squares[y*y%p]+=1
        trace=p-sum(squares[(x*x*x-4*x)%p] for x in range(p))
        assert p==2 or abs(trace)<=p-3
        if p%4==3:assert trace==0
        powers=[1,trace if p!=2 else 0]
        while p**len(powers)<=n:
            powers.append(trace*powers[-1]-p*powers[-2] if p!=2 else 0)
        tables[p]=powers
    values=[0,1]
    for k in range(2,n+1):
        j=k
        v=1
        while j>1:
            p=spf[j];e=0
            while j%p==0:e+=1;j//=p
            v*=tables[p][e]
        values.append(v)
    return values

def eta_quotient(n):
    # q times the product of (1-q^j)^d for the eta factors at 4,8,16.
    a=[0]*(n+1);a[1]=1
    for j in range(4,n+1,4):
        d=-2+8*int(j%8==0)-2*int(j%16==0)
        for _ in range(abs(d)):
            if d>0:
                for k in range(n,j-1,-1):a[k]-=a[k-j]
            else:
                for k in range(j,n+1):a[k]+=a[k-j]
    return a

def reduction_at_two():
    tested=0
    for a,b,c,d,e in product(range(16),repeat=5):
        b2=a*a+4*b;b4=2*d+a*c;b6=c*c+4*e
        b8=a*a*e+4*b*e-a*c*d+b*c*c-d*d
        c4=b2*b2-24*b4
        c6=-b2**3+36*b2*b4-216*b6
        if c6%16:continue
        delta=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
        assert not delta%2 and not c4%2
        tested+=1
    return tested

def main():
    n=2048
    a=coefficients(n)
    assert a==eta_quotient(n)
    norms={i*i+j*j for i in range(isqrt(n)+1) for j in range(isqrt(n)+1)}
    for k,t in enumerate(a):
        assert abs(t)<=k
        if t:assert k%4==1 and k in norms
    h=reduction_at_two()
    print(f'{n} coefficients matched the eta quotient; {sum(bool(k) for k in a)} nonzero. All {16**5} residue models checked, {h} with vanishing c6.')
if __name__=='__main__':main()
