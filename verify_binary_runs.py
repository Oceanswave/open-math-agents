"""Exhaustive small-word tests of run indexing, the continuant, and the carry bound."""
from itertools import groupby

def inspect(n,i):
    bits=bin((1<<n)+i)[3:]
    runs=[sum(1 for _ in group) for _,group in groupby(bits)]
    tally=sum(k for k in runs if k>=5)
    high,low=1,1
    for r in runs:high,low=r*high+low,high
    b=d=1
    for c in bits:
        if c=='1':b+=d
        else:d+=b
    assert (high,low)==(max(b,d),min(b,d))
    return tally

if __name__=='__main__':
    total=0;largest=0
    for n in range(1,17):
        old=inspect(n,0)
        for i in range(1,1<<n):
            now=inspect(n,i)
            diff=abs(now-old)
            assert diff<=5,(n,i,diff)
            largest=max(largest,diff)
            old=now;total+=1
    assert largest==5
    print(total,'adjacent binary words checked; largest change',largest)

