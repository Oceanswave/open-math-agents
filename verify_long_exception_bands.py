"""Derive the long runs again using interval intersections and explicit small subset sums."""
from collections import Counter
from math import isqrt
from pathlib import Path
import re
def main():
    primes=[p for p in range(2,402) if all(p%q for q in range(2,isqrt(p)+1))]
    d=20000
    total=0
    bands=[]
    for p in primes:
        w=p**4
        old=bands+[(total+1,total+w)]
        shifted=([(0,w-d)] if w>=d else [])+[(a+w,b+w) for a,b in bands]
        bands=[(max(a,c),min(b,e)) for a,b in old for c,e in shifted if max(a,c)<=min(b,e)]
        total+=w
    runs=[(a,b+d-1) for a,b in bands if a<=340250525752]
    # Direct enumeration up to and including the greatest endpoint and both neighbors.
    limit=max(b for a,b in runs)+1
    subset={0}
    for p in primes:
        w=p**4
        if w>limit:break
        subset|={x+w for x in subset if x+w<=limit}
    arr=sorted(subset)
    gaps=[(a+1,b-1) for a,b in zip(arr,arr[1:]) if b-a-1>=d]
    assert gaps==runs
    assert Counter(b-a+1 for a,b in runs)=={167272:3,53031:1,37195:17,23996:2}
    doc=(Path(__file__).resolve().parent/'AllLongExceptionRuns.md').read_text()
    listed=[tuple(int(v.replace(',','')) for v in row) for row in re.findall(r'^\| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \|$',doc,re.M)]
    assert listed==[(a,b,b-a+1) for a,b in runs]
    print(f'{len(runs)} maximal runs and {len(subset)} distinct subset sums verified through {limit:,}.')
if __name__=='__main__':main()
