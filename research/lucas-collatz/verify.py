"""Check period exclusions with rational log intervals, and optionally repeat the input census by isqrt."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt

def log_bounds(x):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    z2 = z*z
    term = z
    subtotal = 0
    for i in range(32):
        subtotal += 2*term/(2*i+1)
        term *= z2
    return subtotal, subtotal+2*term/(65*(1-z2))

def verify_period(cutoff, period):
    q = 10**24
    r = isqrt(5*q*q)
    phi_lo, phi_hi = Q(q+r,2*q), Q(q+r+1,2*q)
    shift_lo, shift_hi = Q(q,r+1), Q(q,r)
    l, _ = log_bounds(phi_lo-(1-shift_lo)/cutoff)
    _, h = log_bounds(phi_hi+shift_hi/cutoff)
    log2_l, log2_h = log_bounds(Q(2))
    scale = 10**25
    lo = (scale*l/log2_h).__floor__()
    hi = (scale*h/log2_l).__ceil__()
    pairs = []
    for d in range(1,period+1):
        b = -(-d*lo//scale)
        if d+b <= period and b*scale <= d*hi:
            pairs.append((d+b,d,b))
    return pairs

def up(j):
    return (isqrt(5*(5*j+2)**2)+5*j)//10

def step(k):
    j = (isqrt(5*k*k)-k)//2
    if up(j+1)==k: return j+1
    if up(j)==k: return j
    return 2*k

def census(cutoff):
    good = bytearray(cutoff+1)
    for a,p in [(1,2),(14,122)]:
        k=a
        for i in range(1,p+1):
            k=step(k)
            assert (k==a)==(i==p)
        good[a]=1
    for i in range(1,cutoff+1):
        if good[i]: continue
        path=set()
        k=i
        while k>cutoff or not good[k]:
            if k in path: raise RuntimeError(('unknown cycle',i,k))
            path.add(k)
            k=step(k)
        for k in path:
            if k<=cutoff: good[k]=1
    assert all(good[1:])
    print(f'direct isqrt verified all inputs through {cutoff}')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--census',type=int)
    args=p.parse_args()
    s=2**64
    assert (isqrt(5*s*s)-s)//2==11400714819323198485
    assert isqrt(s*s//5)==8249634742471189717
    pairs=verify_period(10**9,133613)
    assert pairs==[(133613,78863,54750)],pairs
    print('Only possible count pair through period 133613:',pairs)
    if args.census: census(args.census)
