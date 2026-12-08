"""Recount the eliminated parameters and spot-check identities independently of Lean."""
from pathlib import Path
from math import gcd,isqrt
import json
base=Path(__file__).resolve().parent
rows=json.loads((base/'height-rows.json').read_text())
def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))
ps=[b for b,_ in rows if prime(b)]
removed=[p for p in ps if p%16==9]
other=[p for p in ps if p%16!=9]
assert len(removed)==151 and len(other)==87 and all(p%16==1 for p in other)
for r in range(1,64,2):
    for s in range(1,64):
        if gcd(r,s)!=1:continue
        y=r*r+2*s*s
        x=2*r*s
        plus=r**4+4*s**4+12*r*r*s*s
        minus=r**4+4*s**4-12*r*r*s*s
        assert y*y+2*x*x==plus and y*y-4*x*x==minus
        assert plus%16==1 and (s%2 or minus%16==1)
        assert (y-4*r*s)*(y+4*r*s)==minus
        if s%2:assert (y-4*r*s)%8==(y+4*r*s)%8==7
        for q in (3,5,11,13,19,29,37,43,53,59):
            assert plus%q and minus%q
for q in range(3,126,2):
    if not prime(q):continue
    assert (2 in {i*i%q for i in range(q)})==(q%8 in (1,7))
print('151 of 238 prime parameters eliminated; 87 remaining. Quartic and residue identities replayed.')

