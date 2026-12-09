"""Generate kernel-checkable plane inequalities from all descendants of each earlier Farey cell."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from functools import lru_cache
from generate_fan_threshold_certificates import table,find
from explore_local_fan_floors import clip
from pilot_descendant_polygons import area

def cut(c,v,lo,hi,sg):
    a,h,j=v
    l,u=sorted([max(0,a+h*lo),max(0,a+h*hi)])
    A=max(sg*l*l,sg*u*u);B=max(sg*j*l*l,sg*j*u*u);C=c+min(sg*h*l,sg*h*u)
    z=lcm(*(F(x).denominator for x in (A,B,C)))
    return tuple(int(z*x) for x in (A,B,C))
def floats(P,row):
    if not P:return []
    z=max(abs(v) for v in row) or 1
    return clip(P,*(v/z for v in row))
def subtract(x,y):return (x[0]-y[0],x[1]-y[1],2*x[2]-y[2])
def middle(x,y):return (x[0]+y[0],x[1]+y[1],F(x[2]+y[2],2))
def options(L,R,age,dep):
    yield ('.cut true',L,L[2]>=0)
    yield ('.cut false',R,R[2]>=0)
    def descend(l,r,path):
        v=middle(l,r)
        tag='['+','.join('true' if b else 'false' for b in path)+']'
        yield ('.probe '+tag,v,len(path)<age and v[2]>=0)
        if len(path)<dep:
            yield from descend(l,v,path+(False,));yield from descend(v,r,path+(True,))
    yield from descend(L,R,())
def arm(c,t,p,s,a,b,dep=3):
    initial=table(c,t,p,s,a,b)
    P=[(0.,0.),(2.,0.),(2.,512.),(0.,512.)]
    for row in initial:P=floats(P,row)
    def stop(rows):
        f=find(rows)
        if f is not None:return '(.lin '+' '.join(map(str,f))+')'
    def visit(L,R,age,n,rows,poly,skip,limit):
        if not poly or area(poly)<1e-14:
            leaf=stop(rows)
            if leaf:return leaf
            if not poly:return None
        upper=lambda v:max(v[0]+v[1]*a,v[0]+v[1]*b)
        if upper(L)<=0:return '.emptyL'
        if upper(R)<=0:return '.emptyR'
        A=area(poly)
        # Angular bisection costs less than many ambiguous disjunctions.
        if a+F(1,32)<b and age>2:return None
        variants=list(options(L,R,age,dep))
        best=A*(1-1e-9);choice=None
        if limit:
            for idx,(name,v,oriented) in enumerate(variants):
                if idx in skip:continue
                row=cut(c,v,a,b,1);pp=floats(poly,row)
                neg=None if oriented else cut(c,v,a,b,-1);pn=[] if oriented else floats(poly,neg)
                ap,an=area(pp),area(pn)
                score=max(ap,an)+0.2*min(ap,an)
                if not pp and not pn:choice=(idx,name,row,neg,pp,pn);break
                if score<best:
                    best=score;choice=(idx,name,row,neg,pp,pn)
        if choice:
            idx,name,row,neg,pp,pn=choice;used=skip|{idx}
            def go(r,P):
                rs=[r]+rows
                if not P:
                    leaf=stop(rs)
                    if leaf:return leaf
                    return None
                return visit(L,R,age,n,rs,P,used,limit-1)
            x=go(row,pp)
            if x is None:return
            y='.emptyL' if neg is None else go(neg,pn)
            if y is not None:return '('+name+' '+x+' '+y+')'
            return
        if not n:return stop(rows)
        X,Y=subtract(L,R),subtract(R,L)
        if upper(X)>0 and upper(Y)>0 and b-a>F(1,1024):return None
        x=visit(X,R,age+1,n-1,rows,poly,set(),6)
        if x is None:return
        y=visit(L,Y,age+1,n-1,rows,poly,set(),6)
        if y is not None:return '(.advance '+x+' '+y+')'
    return visit((1,-1,-1),(0,1,1),1,16,initial,P,set(),6)

def render(c,depth,dep):
    stats=[0,0,0,0]
    def tree(t,p,s,a,b,k):
        w=arm(c,t,p,s,a,b,dep)
        if w:
            stats[0]+=1;stats[1]+=w.count('(.lin');stats[2]+=w.count('(.probe');stats[3]=max(stats[3],k)
            return '(.node '+w+')'
        if k==depth:raise ValueError((t,p,s,a,b))
        m=(a+b)/2;small=m.limit_denominator(120)
        if a<small<b and min(small-a,b-small)>(b-a)/6:m=small
        l=tree(t,p,s,a,m,k+1);r=tree(t,p,s,m,b,k+1)
        return f'(.split ({m.numerator}/{m.denominator}) '+l+' '+r+')'
    header=['import FullHistoryCertificates','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan',
       'set_option maxRecDepth 75000','set_option maxHeartbeats 400000000',
       f'def historyFloor:ℚ:={c.numerator}/{c.denominator}']
    keys=[]
    for t in range(1,9):
        for p,s in product((False,True),repeat=2):
            name=f'fullHist{t}{int(p)}{int(s)}'
            header.append('private def '+name+':HistoryIntervals:='+tree(t,p,s,F(0),F(1),0))
            keys.append((t,str(p).lower(),str(s).lower(),name))
    header+=['def historyTree:ℕ→Bool→Bool→HistoryIntervals']+[f'  | {t},{p},{s}=>{n}' for t,p,s,n in keys]+[
       '  | _,_,_=>.node (.lin 0 0 0)','theorem history_checked:∀t:Fin 8,∀p s:Bool,',
       '    (historyTree (t.val+1) p s).check historyFloor (t.val+1) p s 0 1=true:=by decide +kernel',
       '#print axioms history_checked','end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    return '\n'.join(header)+'\n',stats
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('floor');ap.add_argument('--output');ap.add_argument('--test',action='store_true')
    ap.add_argument('--depth',type=int,default=24);ap.add_argument('--probes',type=int,default=3)
    args=ap.parse_args();doc,stats=render(F(args.floor),args.depth,args.probes)
    if args.output:
        if args.test:assert Path(args.output).read_text()==doc
        else:Path(args.output).write_text(doc)
    print(args.floor,stats,flush=True)

