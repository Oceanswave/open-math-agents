"""Compare the formal generating function against exact lifts and residue histograms."""
from collections import Counter
from fractions import Fraction
from functools import cache

@cache
def solutions(p,e):
    if e==0:return 1
    roots=int(e==1) if p==2 else 4*int(p%8==1)
    primitive=roots*(p-1)*p**(e-1)
    return primitive+(p**(2*e-2) if e<4 else p**6*solutions(p,e-4))

def coefficients(p,E):
    roots=4*int(p%8==1)
    a=p*p-1-roots*(p-1)
    if p==2:
        numerator=[2,4]
        den={4:-64}
    else:
        numerator=[a,roots*p*(p-1)**2-p*a]
        den={1:-p,4:-p**6,5:p**7}
    terms=[]
    for e in range(E+1):
        val=numerator[e] if e<len(numerator) else 0
        terms.append(val-sum(v*terms[e-j] for j,v in den.items() if j<=e))
    return terms

def evaluate_law(p,z):
    q=Fraction(1,p)
    if p==2:return (Fraction(1,2)+z/4)/(1-z**4/4)
    c=4*int(p%8==1)
    a=1-q*q-c*q*(1-q)
    return (a+(c*(1-q)**2*q-q*a)*z)/((1-q*z)*(1-q*q*z**4))

primes=[n for n in range(2,200) if all(n%k for k in range(2,int(n**.5)+1))]
for p in primes+[73993169,338837713]:
    counts=coefficients(p,80)
    assert all(counts[e]==p*p*solutions(p,e)-solutions(p,e+1) for e in range(81))
    assert evaluate_law(p,Fraction(1))==1
    for e in range(6):
        m=p**(e+1)
        if m>5000:break
        hist=Counter(pow(k,4,m) for k in range(m))
        pe=p**e
        exact=sum(va*vb for a,va in hist.items() for b,vb in hist.items() if (a+b)%pe==0 and (a+b)%m!=0)
        assert exact==counts[e]
print('Verified 81 coefficients per prime for all 46 primes below 200 and both large prime divisors of the minimum.')

