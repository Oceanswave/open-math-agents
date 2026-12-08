"""Verify both class numbers for each prime by the finite Dirichlet character sum."""
from pathlib import Path
from math import isqrt
import json
base=Path(__file__).resolve().parent
rows=json.loads((base/'qin-class-pairs.json').read_text())
height=json.loads((base/'height-rows.json').read_text())
assert [p for p,_,_ in rows]==[p for p,q in height if p==q and p%16==1]
def h(p,d,squares):
    disc=d*p; total=0
    for a in range(1,disc,2):
        u=a%p
        if not u:continue
        chi_p=1 if u in squares else -1
        chi_2=1 if (a%4==1 if d==4 else a%8 in (1,3)) else -1
        total-=a*chi_p*chi_2
    h,r=divmod(total,disc)
    assert r==0 and h>0
    return h
for p,hp,h2p in rows:
    assert p%16==1 and all(p%j!=0 for j in range(2,isqrt(p)+1))
    squares={u*u%p for u in range(1,p)}
    assert (h(p,4,squares),h(p,8,squares))==(hp,h2p)
assert sum(a%16!=b%16 for _,a,b in rows)==64 and len(rows)==87
print("174 class numbers verified by independent exact character sums. Qin's criterion applies to 64 of 87 primes.")

