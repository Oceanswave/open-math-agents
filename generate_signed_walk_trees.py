"""Generate exact sign cases and nonnegative three-row contradictions for 16 earlier Farey rows."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from functools import lru_cache
from generate_fan_threshold_certificates import table,find

sub=lambda x,y:(x[0]-y[0],x[1]-y[1],2*x[2]-y[2])
def make(c,t,p,s,lo,hi):
    ran=lambda v:sorted((v[0]+v[1]*lo,v[0]+v[1]*hi))
    def cut(v,sign):
        h,j=v[1:];l,u=ran(v);l=max(0,l);u=max(0,u)
        row=(max(sign*l*l,sign*u*u),max(sign*j*l*l,sign*j*u*u),c+min(sign*h*l,sign*h*u))
        scale=lcm(*(F(s).denominator for s in row))
        return tuple(int(scale*s) for s in row)
    def walk(rows,L,R,n,changed=None,extra=1):
        if leaf:=find(rows):return '(.lin '+' '.join(map(str,leaf))+')'
        if ran(L)[1]<=0:return '.emptyL'
        if ran(R)[1]<=0:return '.emptyR'
        if changed is not None:
            v=L if changed else R
            pos=walk([cut(v,1)]+rows,L,R,n,extra=extra)
            if pos is None:return
            neg='.emptyL' if v[2]>=0 else walk([cut(v,-1)]+rows,L,R,n,extra=extra)
            if neg is not None:return '(.cut '+str(changed).lower()+' '+pos+' '+neg+')'
            return
        if not n:return
        X,Y=sub(L,R),sub(R,L)
        unknown=ran(X)[1]>0 and ran(Y)[1]>0
        if unknown and not extra:return
        # At a broad undecided split, bisect theta before exploring both histories.
        if unknown and hi-lo>F(1,64):return
        a=walk(rows,X,R,n-1,True,extra-unknown)
        if a is None:return
        b=walk(rows,L,Y,n-1,False,extra-unknown)
        if b is not None:return '(.advance '+a+' '+b+')'
    return walk(table(c,t,p,s,lo,hi),(1,-1,-1),(0,1,1),16)
def tree(c,t,p,s,a,b,depth,stats):
    w=make(c,t,p,s,a,b)
    if w:
        stats[0]+=1;stats[1]+=w.count('(.lin');stats[2]=max(stats[2],depth)
        return '(.node '+w+')'
    if depth>=27:raise ValueError((t,p,s,a,b))
    m=(a+b)/2
    return '(.split '+tree(c,t,p,s,a,m,depth+1,stats)+' '+tree(c,t,p,s,m,b,depth+1,stats)+')'
def render(c):
    out=['import SignedWalkCertificate','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan',
        'set_option maxRecDepth 50000','set_option maxHeartbeats 100000000',f'def signedFloor:ℚ:={c.numerator}/{c.denominator}']
    keys=[];stats=[0,0,0]
    for t in range(1,9):
        for p,s in product((False,True),repeat=2):
            name=f'signedWalk{t}{int(p)}{int(s)}'
            out.append('private def '+name+':WalkIntervals:='+tree(c,t,p,s,F(0),F(1),0,stats))
            keys.append((t,str(p).lower(),str(s).lower(),name))
    out+=['def signedWalk:ℕ→Bool→Bool→WalkIntervals']
    out.extend(f'  | {t},{p},{s}=>{name}' for t,p,s,name in keys)
    out+=['  | _,_,_=>.node (.lin 0 0 0)','theorem signed_walks_checked:∀t:Fin 8,∀p s:Bool,',
        '    (signedWalk (t.val+1) p s).check signedFloor (t.val+1) p s 0 1=true:=by decide +kernel',
        '#print axioms signed_walks_checked','end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    return '\n'.join(out)+'\n',stats
if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser();a.add_argument('floor',nargs='?',default='8/65');a.add_argument('--write',action='store_true');a.add_argument('--verify',action='store_true')
    z=a.parse_args();out,stats=render(F(z.floor))
    cert=Path(__file__).resolve().parent/'CertifiedSignedWalks.lean'
    if z.write:cert.write_text(out)
    if z.verify:assert out==cert.read_text()
    print(f'Floor {z.floor}, {stats[0]} theta intervals, {stats[1]} Farkas leaves, maximum theta depth {stats[2]}')

