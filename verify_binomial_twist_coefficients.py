"""Compare centered binomial prime traces, exact coefficient support, and finite Abel summation."""
from fractions import Fraction
from math import comb,isqrt
from pathlib import Path
import json
from verify_arithmetic_curve_coefficients import coefficients,sieve

def jacobi(a,b):
    value=1
    a%=b
    while a:
        while a%2==0:
            a//=2
            if b%8 in (3,5):value=-value
        a,b=b,a
        if a%4==b%4==3:value=-value
        a%=b
    return value if b==1 else 0

def check():
    N=8192
    primes,_=sieve(N)
    values=coefficients(N)
    split=0
    for p in primes:
        if p%4!=1:continue
        x=comb((p-1)//2,(p-1)//4)%p
        centered=x if 2*x<=p else x-p
        assert centered==values[p] and x!=0
        split+=1
    norms={a*a+b*b for a in range(isqrt(N)+1) for b in range(isqrt(N)+1)}
    for n in range(N+1):
        assert bool(values[n]) == (n%2==1 and n in norms)
    params=[r[0] for r in json.loads(Path(__file__).with_name('even-twist-symbols.json').read_text())['twists']]
    assert len(params)==len(set(params))==251
    for b in params:
        partial=0
        weighted=Fraction(0)
        differences=Fraction(0)
        for n in range(1,257):
            a=jacobi(n,b)*values[n]
            weighted+=Fraction(a,n)
            partial+=a
            if n in (8,16,32,64,128,256):
                assert weighted==Fraction(partial,n)+differences
            differences+=Fraction(partial,n*(n+1))
    print(f'{split} centered binomial traces matched point counts. Exact support checked at all 8193 indices from 0 through 8192. Abel summation checked at six cutoffs for each of 251 twists.')
if __name__=='__main__':check()
