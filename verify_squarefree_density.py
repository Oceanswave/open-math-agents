from fractions import Fraction
from math import gcd, isqrt

from verify_quartic_square_tail import primes_to


def check():
    for p in [2,3,5,7,11,13,17,19]:
        m = p*p
        squares = {r for r in range(m) if (r**4+1)%m==0}
        directions = 4 if p%8==1 else 0
        assert len(squares)==directions
        miss = population = 0
        powers = [pow(r,4,m) for r in range(m)]
        for x, xp in enumerate(powers):
            for y, yp in enumerate(powers):
                if x%p or y%p:
                    population += 1
                    miss += (xp+yp)%m!=0
        assert Fraction(miss,population) == 1-Fraction(directions,p*(p+1))
    B = 1_000_000
    unit = 10**20
    lo = hi = unit
    factors = 0
    for p in primes_to(B):
        if p%8==1:
            den = p*(p+1)
            lo = lo*(den-4)//den
            hi = (hi*(den-4)+den-1)//den
            factors += 1
    lo -= 4*unit//B
    assert lo*10**7 > 9816603*unit
    assert hi*10**7 < 9816644*unit
    print(f'Checked eight full residue censuses and {factors} Euler factors through {B}.')
    print(f'Directed integer enclosure {lo}/{unit} <= density <= {hi}/{unit}.')


if __name__=='__main__':
    check()

