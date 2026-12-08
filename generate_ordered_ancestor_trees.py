"""Produce and replay exact Farkas leaves for the signed first-fan and its earlier parents."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import argparse
from generate_fan_threshold_certificates import table,find

def all_rows(c,t,pos,sign,lo,hi):
    rows=table(c,t,pos,sign,lo,hi)
    L,R=(1,-1,-1),(0,1,1)
    sub=lambda u,v:(u[0]-v[0],u[1]-v[1],2*u[2]-v[2])
    def ran(v):return sorted((v[0]+v[1]*lo,v[0]+v[1]*hi))
    for _ in range(16):
        X,Y=sub(L,R),sub(R,L)
        if ran(X)[1]<=0:R=v=Y
        elif ran(Y)[1]<=0:L=v=X
        else:break
        a,h,j=v
        if h>=0 and j>=0:
            U,V=ran(v)
            row=(V*V,V*V*j,c+h*U)
            scale=lcm(*(F(s).denominator for s in row))
            rows.append(tuple(int(scale*s) for s in row))
    return rows

def build(c,t,pos,sign,lo,hi,depth,stats):
    stats[1]=max(stats[1],depth)
    leaf=find(all_rows(c,t,pos,sign,lo,hi))
    if leaf:
        stats[0]+=1
        return '(.leaf '+' '.join(map(str,leaf))+')'
    if depth>=34:raise ValueError((t,pos,sign,lo,hi))
    mid=(lo+hi)/2
    return '(.split '+build(c,t,pos,sign,lo,mid,depth+1,stats)+' '+build(c,t,pos,sign,mid,hi,depth+1,stats)+')'

def render(c):
    out=['import AncestorLinearCuts','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan',
        'set_option maxRecDepth 30000','set_option maxHeartbeats 20000000',
        f'def ancestorFloor:ℚ:={c.numerator}/{c.denominator}',
        'def ancestorTable (t:ℕ) (p s:Bool) (lo hi:ℚ):List Inequality:=',
        '  fanTable ancestorFloor t p s lo hi ++ pastCuts ancestorFloor lo hi 16 ⟨1,-1,-1⟩ ⟨0,1,1⟩']
    keys=[];stats=[0,0]
    for t in range(1,9):
        for p,s in product([False,True],repeat=2):
            tree=build(c,t,p,s,F(0),F(1),0,stats)
            name=f'orderedTree{t}{int(p)}{int(s)}'
            out.append(f'private def {name}:IntervalCertificate:={tree}')
            keys.append((t,str(p).lower(),str(s).lower(),name))
    out+=['def orderedTree:ℕ→Bool→Bool→IntervalCertificate']
    out.extend(f'  | {t},{p},{s}=>{name}' for t,p,s,name in keys)
    out+=['  | _,_,_=>.leaf 0 0 0','theorem ordered_trees_checked : ∀t:Fin 8,∀p s:Bool,',
        '    (orderedTree (t.val+1) p s).check (ancestorTable (t.val+1) p s) 0 1=true:= by decide +kernel',
        '#print axioms ordered_trees_checked','end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    return '\n'.join(out)+'\n',stats

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('floor',nargs='?',default='21/170')
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--verify',action='store_true')
    args=ap.parse_args()
    c=F(args.floor);out,stats=render(c)
    cert=Path(__file__).resolve().parent/'CertifiedOrderedAncestorTrees.lean'
    if args.write:cert.write_text(out)
    if args.verify:assert cert.read_text()==out
    print(f'Floor {c}, {stats[0]} exact Farkas leaves, maximum bisection depth {stats[1]}',flush=True)

