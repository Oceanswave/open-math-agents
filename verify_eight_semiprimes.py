"""Enumerate prime assignments independently of the Lean divisor enumeration."""
from itertools import product
from math import prod,isqrt
from pathlib import Path
import json,re
root=Path(__file__).resolve().parent
rows=json.loads((root/'height-rows.json').read_text())
def least_factor(b):
    return next((n for n in range(2,isqrt(b)+1) if b%n==0),b)
def local(m,w):
    A,B,C,D=({a*x*x%m for x in range(m)} for a in w)
    return any((u or v) and (m!=8 or (u+v)%2) and (v-u)%m in C and (v+u)%m in D
               for u in A for v in B)
proved=[]
for b,_ in rows:
    p=least_factor(b)
    if p==b:continue
    q=b//p
    assert p!=q and least_factor(q)==q and p%8==q%8==1
    weights={tuple(prod(t for t,i in zip((2,p,q),locations) if i==j) for j in range(4))
             for locations in product(range(4),repeat=3)}
    assert len(weights)==64
    forms={w for w in weights if local(8,w) and local(p,w)}
    principal={(2*b,1,1,1),(2,b,1,1),(2,1,b,1),(2,1,1,b)}
    if b%16==9 and forms<=principal:
        assert forms==principal
        proved.append(b)
assert proved==[697,1241,3961,3977,5321,7913,8249,8857]
remaining=[b for b,_ in rows if b not in proved and not (least_factor(b)==b and b%16==9)]
source=(root/'RemainingTunnellAreas.lean').read_text()
assert remaining==json.loads(re.search(r'def remainingAreas:List ℕ:=(\[[^\]]+\])',source)[1])
assert len(remaining)==92 and [b for b in remaining if least_factor(b)!=b]==[1649,3281,6001,6953,9673]
print('Eight semiprime obstructions, all sixty-four assignments each; 87 primes and five semiprimes remain.')

