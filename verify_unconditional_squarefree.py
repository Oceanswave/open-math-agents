from fractions import Fraction
from math import gcd

from verify_quartic_square_tail import primes_to


def check():
    lo_pi = Fraction(314159265358979323846,10**20)
    hi_pi = Fraction(314159265358979323847,10**20)
    B=1_000_000
    unit=10**20
    lo=hi=unit
    for p in primes_to(B):
        if p%8!=1:
            continue
        d=p*(p+1)
        lo=lo*(d-4)//d
        hi=(hi*(d-4)+d-1)//d
    l=6/hi_pi**2*(Fraction(lo,unit)-Fraction(4,B))
    u=6/lo_pi**2*Fraction(hi,unit)
    assert Fraction(5967779,10**7)<l<u<Fraction(5967804,10**7)
    for H in (8,16,32,64):
        primes=primes_to(2*H**2)
        total=primitive_count=0
        for x in range(1,H+1):
            for y in range(1,H+1):
                n=x**4+y**4
                free=all(n%(p*p) for p in primes if p*p<=n)
                total+=free
                primitive_count+=free and gcd(x,y)==1
        assert total==primitive_count
    print('Directed unconditional enclosure 0.5967779 < density < 0.5967804; four exhaustive positive boxes checked.')


if __name__=='__main__':
    check()

