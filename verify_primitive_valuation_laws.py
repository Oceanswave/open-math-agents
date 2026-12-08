from collections import Counter
from fractions import Fraction
from math import gcd

def factors(m):
    p=2
    while p*p<=m:
        e=0
        while m%p==0:
            m//=p
            e+=1
        if e:
            yield p,e
        p+=1
    if m>1:
        yield m,1

def rate(m):
    r=Fraction(1)
    for p,e in factors(m):
        roots=int(e==1) if p==2 else 4*int(p%8==1)
        r*=Fraction(roots,p**(e-1)*(p+1))
    return r

def population(m):
    r=1
    for p,e in factors(m):
        r*=p**(2*(e-1))*(p*p-1)
    return r

def census(m):
    pop=hits=0
    fourth=[pow(x,4,m) for x in range(m)]
    for x in range(m):
        divisor=gcd(x,m)
        for y in range(m):
            if gcd(divisor,y)!=1:
                continue
            pop+=1
            hits+=(fourth[x]+fourth[y])%m==0
    return pop,hits

def check_lifts(p,e):
    modulus=p**e
    value=sum(pow(z,4,modulus)==(-1)%modulus for z in range(modulus))
    phi=modulus-modulus//p
    assert Fraction(value*phi,population(modulus))==rate(modulus)

if __name__=='__main__':
    tested=list(range(1,162))+[17**2,2*17**2,17*41,3*17*41]
    for m in tested:
        pop,hits=census(m)
        assert pop==population(m) and Fraction(hits,pop)==rate(m)
    powers=[(p,e) for p in (2,3,5,7,17,41,73) for e in range(1,6) if p**e<200000]
    for p,e in powers:
        check_lifts(p,e)
        if p%8==1:
            assert rate(p**e)-rate(p**(e+1))==Fraction(4*(p-1),p**e*(p+1))
    assert rate(1)==1 and rate(2)==Fraction(1,3) and rate(4)==0 and rate(17*41)==rate(17)*rate(41)
    print(f'Checked primitive residues at {len(tested)} moduli and lifted root counts at {len(powers)} prime powers.')

