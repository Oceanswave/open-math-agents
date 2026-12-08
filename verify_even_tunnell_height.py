"""Recompute the signed theta coefficients, admissible parameters and complete low-height searches."""
from math import isqrt
from pathlib import Path
import json

root=Path(__file__).resolve().parent
def counts(c, bound):
    out=[0]*10001
    for x in range(-50,51):
        for y in range(-100,101):
            base=4*x*x+y*y
            if base>10000: continue
            for z in range(-bound,bound+1):
                k=base+c*z*z
                if k<=10000:out[k]+=1
    return out

def factors(n):
    primes=[]
    d=2
    while d*d<=n:
        while n%d==0:
            primes.append(d);n//=d
        d+=1
    return primes+([n] if n>1 else [])

A,B=counts(32,17),counts(8,35)
excluded={4721,4777,6497,6577,9881,1513,2329,2993,4369,4633,7081,7361,7769,8633,9809}
rows=[]
tests=0
for b in range(9,10001,8):
    fs=factors(b)
    if b in excluded or any(p%8!=1 for p in fs) or len(fs)!=len(set(fs)) or 2*A[b]==B[b]:continue
    p=max(fs);rows.append([b,p])
    for u in range(1,p):
        for v in [p]+([p-u] if 2*u<p else []):
            n=b*2*u*v*(v-u)*(v+u)
            assert isqrt(n)**2!=n,(b,u,v)
            tests+=1
assert rows==json.loads((root/'height-rows.json').read_text())
assert len(rows)==251 and sum(b==p for b,p in rows)==238
print(f'{len(rows)} unbalanced parameters, 238 primes, 13 semiprimes, {tests:,} nonsquare line tests.')

