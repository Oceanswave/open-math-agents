from collections import Counter
from fractions import Fraction
from math import gcd
from itertools import product

def divides_count(p, modulus):
    frequencies=Counter(pow(x,4,modulus) for x in range(p*p))
    return sum(n*frequencies.get((-r)%modulus,0) for r,n in frequencies.items())

def test_local():
    for p in (17,41,73,89,97,113,137,193):
        total=p**4
        both=sum(x%p==0 for x in range(p*p))**2
        hits=divides_count(p,p)-divides_count(p,p*p)
        assert both==p*p and total-both==p*p*(p-1)*(p+1)
        assert Fraction(hits,total-both)==Fraction(4*(p-1),p*(p+1))
        assert hits==4*p*(p-1)**2

def test_period():
    p,q=17,41
    periods=[k*k for k in (p,q)]
    M=periods[0]*periods[1]
    statuses={}
    for k in (p,q):
        witness={}
        for a in range(k):
            for b in range(k+1):
                total=a**4+b**4
                tag=(a%k!=0 or b%k!=0,total%k==0 and total%(k*k)!=0)
                witness.setdefault(tag,(a,b))
        assert len(witness)==3
        statuses[k]=witness
    def crt(u,v):
        m,n=periods
        return (u+m*((v-u)*pow(m,-1,n)%n))%M
    for s,t in product(statuses[p],statuses[q]):
        a,b=statuses[p][s]
        c,d=statuses[q][t]
        x,y=crt(a,c),crt(b,d)
        for k,tag in ((p,s),(q,t)):
            f=x**4+y**4
            assert (x%k!=0 or y%k!=0,f%k==0 and f%(k*k)!=0)==tag

def test_tail():
    count=0
    for H in range(1,96):
        gs=Counter(gcd(x,y) for x in range(1,H+1) for y in range(1,H+1))
        for B in range(1,H+2):
            tail=sum(n for d,n in gs.items() if d>B)
            assert B*tail<=H**2
            clean=lambda g:all(g%p for p in range(2,B+1) if all(p%d for d in range(2,int(p**0.5)+1)))
            if B<=8:
                assert sum(n for g,n in gs.items() if clean(g))-gs[1]<=tail
            count+=1
    return count

if __name__=='__main__':
    test_local()
    test_period()
    print(f'Checked eight complete local distributions, nine CRT combinations and {test_tail()} positive-box gcd-tail bounds.')

