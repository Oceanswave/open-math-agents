"""Compare the triple formulas with directed differences in GAP multiplication tables."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys

def check_group(table):
    n=len(table)
    inverse=[row.index(0) for row in table]
    orders=[]
    for a in range(n):
        x=a;d=1
        while x:
            x=table[a][x];d+=1
        orders.append(d)
    invs=[a for a in range(n) if orders[a]==2]
    t=len(invs)
    k=sum(table[a][b]==table[b][a] for a in invs for b in invs if a!=b)
    a3=orders.count(3)
    a4=orders.count(4)
    ordinary=singleton=0
    for a,b in combinations(range(1,n),2):
        # Directed differences y*x^{-1} in the normalized triple {1,a,b}.
        multiplicities=Counter([a,b,inverse[a],inverse[b],table[a][inverse[b]],table[b][inverse[a]]]).values()
        ordinary+=2 in multiplicities
        singleton+=1 in multiplicities
    f1,rem=divmod(n*ordinary,3);assert rem==0
    f2,rem=divmod(n*singleton,3);assert rem==0
    assert 6*f1==n*(3*t*(n-2)-3*t*(t-1)+k+3*(n-1-t-a3-a4))
    assert 6*(comb(n,3)-f2)==n*(k+3*a4+a3)
    if n<=16:
        direct=[0,0]
        for triple in combinations(range(n),3):
            A=set(triple)
            sizes={sum(table[g][x] in A for x in A) for g in range(n)}
            direct[0]+=2 in sizes
            direct[1]+=1 in sizes
        assert direct==[f1,f2]
    return f1,f2

def numbers(path):
    with open(path) as stream:
        for line in stream:
            for token in line.split():
                yield int(token)

if __name__=='__main__':
    total=0
    for path in sys.argv[1:]:
        it=numbers(path)
        while (n:=next(it,None)) is not None:
            index=next(it)
            table=[[next(it) for _ in range(n)] for _ in range(n)]
            check_group(table)
            total+=1
        print(total,'group tables verified through',path,flush=True)
