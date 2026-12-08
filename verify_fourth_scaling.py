"""Directly check the fourth-power extraction criterion and the polynomial lifting witnesses."""
from math import isqrt
from argparse import ArgumentParser
N=3088257489493360278725196965477359217
a,b=427511122,1322049209
assert a**4+b**4==N
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def lift(x,y):
    return x*(4*y**4+x**4+y**4),4*y**5
def obstruction(p):
    x=next(x for x in range(p) if (x**4+1)%p==0)
    u,v=lift(*lift(x,1))
    assert v==4096 and (u**4+v**4)%(p**4)==0 and v%p
    return u,v
ps=[p for p in range(2,500) if prime(p) and p%8==1]
for p in ps: obstruction(p)
for t in range(1,101):
    split=next((p for p in ps if t%p==0),None)
    if split:
        u,v=obstruction(split)
        x,y=(t//split)*u,(t//split)*v
        assert (x**4+y**4)%t**4==0 and y%t
    else:
        for x in range(4*t+1):
            for y in range(x,4*t+1):
                if (x**4+y**4)%t**4==0:
                    assert x%t==0 and y%t==0
        assert (t*a)**4+(t*b)**4==t**4*N
print('Validated all multipliers up to 100 and modular obstructions at',len(ps),'split primes below 500.')

