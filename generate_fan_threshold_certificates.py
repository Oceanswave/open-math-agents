from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from math import lcm
import argparse


def table(c,t,pos,sign,lo,hi):
    rows=[(1,0,c),(0,1,0)]
    def old(k):
        return ((hi+k)**2,(hi+k)**2/2**k,lo+k+c)
    def new(k):
        return (-(lo+k)**2,-(lo+k)**2/2**k,c-hi-k)
    rows+=[new(t)]
    L,U=1-hi,1-lo
    rows.append((-L**2,U**2,L+c) if pos else (U**2,-L**2,c-U))
    rows.append(old(6) if sign else new(6))
    rows.extend(old(k) for k in range(t))
    return [tuple(int(scale*x) for x in row) for row in rows if (scale:=lcm(*(F(x).denominator for x in row)))]


def find(rows):
    def cross(u,v):
        return u[0]*v[1]-v[0]*u[1]
    for i,j,k in combinations(range(len(rows)),3):
        u,v,w=rows[i],rows[j],rows[k]
        a,b,c=cross(v,w),cross(w,u),cross(u,v)
        rhs=a*u[2]+b*v[2]+c*w[2]
        if min(a,b,c)>=0 and rhs>0:return i,j,k
        if max(a,b,c)<=0 and rhs<0:return j,i,k


def build(c,t,pos,sign,lo,hi,depth,stats):
    stats[1]=max(stats[1],depth)
    leaf=find(table(c,t,pos,sign,lo,hi))
    if leaf:
        stats[0]+=1
        return '(.leaf '+' '.join(map(str,leaf))+')'
    if depth==23:
        raise ValueError((c,t,pos,sign,lo,hi))
    mid=(lo+hi)/2
    return '(.split '+build(c,t,pos,sign,lo,mid,depth+1,stats)+' '+build(c,t,pos,sign,mid,hi,depth+1,stats)+')'


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('num',type=int);p.add_argument('den',type=int)
    p.add_argument('--write',action='store_true');args=p.parse_args()
    c=F(args.num,args.den)
    dest=['import RelaxedFanConstraints','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan','set_option maxRecDepth 18000','set_option maxHeartbeats 9000000','']
    stats=[0,0]
    names=[]
    for t in range(1,9):
        group=[]
        for pos,sign in product((False,True),repeat=2):
            spec=build(c,t,pos,sign,F(0),F(1),0,stats)
            name=f'fanTree{t}{int(pos)}{int(sign)}'
            dest.append(f'private def {name}:IntervalCertificate:={spec}')
            group.append(name)
        names.append(group)
    dest+=['def fanTree:ℕ→Bool→Bool→IntervalCertificate']
    for t,group in enumerate(names,1):
        for (pos,sign),name in zip(product(('false','true'),repeat=2),group):
            dest.append(f'  | {t},{pos},{sign}=>{name}')
    dest+=['  | _,_,_=>.leaf 0 0 0','',f'def selectedFloor:ℚ:={c.numerator}/{c.denominator}','',
      'theorem check_fan_trees:∀t:Fin 8,∀p s:Bool,(fanTree (t.val+1) p s).check (fanTable selectedFloor (t.val+1) p s) 0 1=true:=by',
      '  decide +kernel','#print axioms check_fan_trees','end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    if args.write:
        Path('CertifiedFirstFanTrees.lean').write_text('\n'.join(dest)+'\n')
    print(c,stats)

