"""Independent sum-of-two-squares census by Hensel lifting, CRT and Cornacchia."""
from itertools import product
from math import gcd, isqrt, prod

FACTORS = [(17,3,1,4),(73993169,2,988,8545),(338837713,2,4567,17832)]
N = prod(p**e for p,e,_,_ in FACTORS)


def roots(p,e,a,b):
    r = a*pow(b,-1,p) % p
    modulus = p
    for _ in range(1,e):
        assert (r*r+1) % modulus == 0
        r += modulus*(-((r*r+1)//modulus)*pow(2*r,-1,p) % p)
        modulus *= p
    assert (r*r+1) % modulus == 0
    return r,modulus-r


def census():
    result=set()
    for powers in product(*(range(e//2+1) for p,e,a,b in FACTORS)):
        g=prod(p**h for (p,e,a,b),h in zip(FACTORS,powers))
        simple=[(p,e-2*h,a,b) for (p,e,a,b),h in zip(FACTORS,powers) if e>2*h]
        n=N//(g*g)
        for choices in product(*(roots(p,e,a,b) for p,e,a,b in simple)):
            r=0
            for z,(p,e,a,b) in zip(choices,simple):
                m=p**e
                r+=z*(n//m)*pow(n//m,-1,m)
            r%=n
            assert (r*r+1)%n==0
            j=n
            while r*r>n:
                j,r=r,j%r
            s=isqrt(n-r*r)
            if s*s+r*r==n and gcd(r,s)==1:
                result.add(tuple(sorted((g*r,g*s))))
    return sorted(result)


if __name__ == '__main__':
    rows=census()
    primitive=[pair for pair in rows if gcd(*pair)==1]
    squares=[tuple(isqrt(x) for x in pair) for pair in rows if all(isqrt(x)**2==x for x in pair)]
    assert len(rows)==18 and len(primitive)==4
    assert squares==[(427511122,1322049209)]
    for x,y in primitive:
        print('primitive',x,y)
    print('unordered positive pairs',len(rows),'signed ordered pairs',8*len(rows),'square-coordinate pairs',squares)

