"""Manin-symbol paths from continued fractions, with quadratic characters from square residues."""
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path
import json
d=Path(__file__).resolve().parent
data=json.loads((d/'even-twist-symbols.json').read_text())
weights=data['symbols']
pairs=[(c,1) for c in range(64)]+[(1,d) for d in range(0,64,2)]
def edge(c,d):
    if d%2: i=c*pow(d,-1,64)%64
    else: i=64+(d*pow(c,-1,64)%64)//2
    return weights[i]
for c,d0 in pairs:
    assert edge(c,d0)+edge(d0,-c)==0
    # Paths infinity -> 0 -> 1 -> infinity under the same oriented matrix.
    assert edge(c,d0)+edge(d0,-c-d0)+edge(-c-d0,c)==0
    assert edge(-c,d0)==edge(c,d0)
def path(a,b):
    # Include the first edge from infinity to zero, then use consecutive convergents.
    l,m=0,1
    sign=-1
    acc=edge(l,m)
    while a:
        k,v=divmod(b,a)
        l,m=m,k*m+l
        acc+=edge(sign*l,m)
        sign=-sign
        a,b=v,a
    return acc
@cache
def squares(p):return {i*i%p for i in range(1,(p+1)//2)}
def ch(a,p):return 0 if a%p==0 else 1 if a%p in squares(p) else -1
def main():
    from collections import Counter
    counts=Counter()
    for b,p,total in data['twists']:
        h=b//p
        assert total>0 and b%4==1 and (h==1 or h!=p)
        s=sum(ch(a,p)*(ch(a,h) if h>1 else 1)*path(a,b) for a in range(1,b))
        assert s==total,(b,s,total)
        counts[total]+=1
    print(f"{len(data['twists'])} exact nonzero twisted sums, normalized by four times the positive modular symbol. Frequencies {dict(sorted(counts.items()))}.")
if __name__=='__main__':main()

