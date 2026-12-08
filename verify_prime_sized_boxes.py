"""Independent inverse-slope scan, with roots obtained by solving two quadratics."""
import json
from math import isqrt
from pathlib import Path
d=Path(__file__).resolve().parent
table=json.loads((d/'prime-sized-boxes.json').read_text())
primes=[p for p,h,k in json.loads((d/'qin-class-pairs.json').read_text()) if (h-k)%16==0]
assert [p for p,_,_ in table]==primes and len(primes)==23
tally=0
for p,stored,count in table:
    sqrt={}
    for a in range(p):
        sqrt.setdefault(a*a%p,[]).append(a)
    inner=[sqrt[p-1], [(-6+4*b)%p for b in sqrt[2]], [(6+4*b)%p for b in sqrt[2]]]
    families=[sorted(a for b in S for a in sqrt.get(b,[])) for S in inner]
    assert families==stored and all(len(S)==4 for S in families)
    tested=0
    for k,S in enumerate(families):
        for root in S:
            inverse=pow(root,-1,p)
            for r in range(1,p):
                s=(inverse*r)%p
                R,Sq=r*r,s*s
                if k==0:
                    n=R*R+Sq*Sq
                elif k==1:
                    n=(R-2*Sq)**2+(4*r*s)**2
                else:
                    n=(R+2*Sq-4*r*s)*(R+2*Sq+4*r*s)
                v,rem=divmod(n,p)
                assert rem==0
                if v>0:
                    assert isqrt(v)**2!=v
                    tested+=1
    assert tested==count
    tally+=tested
assert tally==1539748
print(f"{len(table)} primes, 69 quartics, 276 modular slopes and {tally:,} positive values checked by inverse slope.")

