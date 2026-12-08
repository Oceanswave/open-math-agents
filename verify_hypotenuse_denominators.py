"""Rebuild the square search directly from divisors of b and denominators."""
from pathlib import Path
import json
from math import isqrt
K=256
def replay(rows):
    total=0
    for b,_ in rows:
        n=2*b
        ds=[q for q in range(1,n+1) if n%q==0]
        for k in range(1,K+1):
            for r in range(1,k+1):
                if k%r:continue
                for e in ds:
                    A=e*r*r
                    B=(n//e)*(k//r)**2
                    w2=(A+B)**2+4*A*B
                    assert isqrt(w2)**2!=w2,(b,k,e,r)
                    total+=1
    return total
if __name__=='__main__':
    rows=json.loads((Path(__file__).resolve().parent/'height-rows.json').read_text())
    tests=replay(rows)
    print(f'{len(rows)} candidate areas, even denominators through {2*K}, {tests:,} exact square tests.')

