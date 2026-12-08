"""Compute Manin and Hecke relations on the 96 projective classes at level 64."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
import json
from verify_even_twist_symbols import edge,pairs,weights
def key(c,d):
    if d%2:return c*pow(d,-1,64)%64
    return 64+(d*pow(c,-1,64)%64)//2
def path(x):
    if x is None:return Counter()
    a,b=x.numerator%x.denominator,x.denominator
    r=Counter({key(0,1):1})
    left,right=0,1
    sign=-1
    while a:
        k,v=divmod(b,a)
        left,right=right,k*right+left
        r[key(sign*left,right)]+=1
        a,b=v,a
        sign=-sign
    return r
def cusps(c,d):
    if d==1:return None if c==0 else Q(1,c),Q(0)
    assert c==1
    return Q(0),None if d==0 else Q(-1,d)
def scaled(x,k,j,p):
    return None if x is None else (k*x+j)/p
def relations():
    for i,(c,d) in enumerate(pairs):
        yield 'S',i,Counter((i,key(d,-c)))
        yield 'R',i,Counter((i,key(d,-c-d),key(-c-d,c)))
        row=Counter({i:1});row[key(-c,d)]-=1
        yield 'plus',i,row
    for p,ap in [(3,0),(5,2),(7,0),(2,0)]:
        for i,(c,d) in enumerate(pairs):
            x,y=cusps(c,d)
            r=Counter({i:-ap})
            matrices=[(1,j,p) for j in range(p)]
            if p%2:matrices.append((p,0,1))
            for a,j,t in matrices:
                r.update(path(scaled(y,a,j,t)))
                r.subtract(path(scaled(x,a,j,t)))
            yield 'T'+str(p),i,r
def solve():
    pivots={}
    choice=[]
    for ty,i,r in relations():
        val=sum(v*weights[j] for j,v in r.items())
        assert val==0,(ty,i,val)
        row=[r.get(j,0)%101 for j in range(96)]
        for j in sorted(pivots):
            if row[j]:
                v=row[j]
                row=[(a-v*b)%101 for a,b in zip(row,pivots[j])]
        t=next((j for j,x in enumerate(row) if x),None)
        if t is None:continue
        f=pow(row[t],-1,101)
        pivots[t]=[v*f%101 for v in row]
        choice.append((ty,i))
    print('rank',len(pivots),'selected',Counter(ty for ty,_ in choice),'free', sorted(set(range(96))-pivots.keys()))
    assert len(pivots)==95 and Counter(ty for ty,_ in choice)=={'S':29,'R':32,'plus':25,'T3':7,'T5':2}
    return choice
if __name__=='__main__':solve()

