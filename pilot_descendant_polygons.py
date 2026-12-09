"""Screen descendant floor constraints by clipping the two-variable feasible polygons."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import inf
from generate_fan_threshold_certificates import table
from explore_local_fan_floors import clip

def mid(A,B):return (A[0]+B[0],A[1]+B[1],(A[2]+B[2])/2)
def nodes(d):
    got=[]
    def visit(A,B,path):
        v=mid(A,B)
        got.append((path,v))
        if len(path)<d:
            visit(A,v,path+'0');visit(v,B,path+'1')
    visit((1,-1,-1.),(0,1,1.),'')
    return got

def valid(poly,row):
    scale=max(abs(x) for x in row) or 1
    return clip(poly,*(float(x/scale) for x in row))

def cut(v,c,lo,hi,side):
    a,h,j=v
    l,r=sorted((a+h*lo,a+h*hi));l=max(0,l);r=max(0,r)
    return (max(side*l*l,side*r*r),max(side*j*l*l,side*j*r*r),c+min(side*h*l,side*h*r))

def area(P):
    return abs(sum(P[i][0]*P[i-1][1]-P[i][1]*P[i-1][0] for i in range(len(P))))/2

def sample(c,t,p,s,lo,hi,depth,nd):
    poly=[(0.,0.),(2.,0.),(2.,512.),(0.,512.)]
    for r in table(c,t,p,s,lo,hi):
        poly=valid(poly,r)
        if not poly:return True
    a,b=float(lo),float(hi);C=float(c)
    L,R=(1,-1,-1.),(0,1,1.)
    vs=[]
    for _ in range(16):
        sub=lambda u,v:(u[0]-v[0],u[1]-v[1],2*u[2]-v[2])
        X,Y=sub(L,R),sub(R,L)
        if max(X[0]+X[1]*a,X[0]+X[1]*b)<=0:R=Y;vs.append((Y,Y[2]>=0))
        elif max(Y[0]+Y[1]*a,Y[0]+Y[1]*b)<=0:L=X;vs.append((X,X[2]>=0))
        else:break
    vs.extend((v,False) for _,v in nd)
    rows=[(cut(v,C,a,b,1),None if orient else cut(v,C,a,b,-1)) for v,orient in vs]
    def prune(P,remaining,n):
        size=area(P)
        if not size:return True
        best=inf;option=None
        for i in remaining:
            u,v=rows[i];plus=valid(P,u);minus=valid(P,v) if v else []
            if not plus and not minus:return True
            A=area(plus);B=area(minus)
            # Prefer a strong one-sided contraction over opening a weak disjunction.
            score=max(A,B)+0.3*min(A,B)
            if score+1e-11*size<best and score<0.995*size:
                best=score;option=(i,plus,minus)
        if n==0 or option is None:return False
        i,L,R=option;rem=remaining-{i}
        return all(prune(piece,rem,n-1) for piece in [L,R] if piece)
    return prune(poly,set(range(len(rows))),depth)
def run(c,limit,deep):
    nd=nodes(deep);stats=[0,0];bad=[]
    for t in range(1,9):
        for p,s in product((False,True),repeat=2):
            def tree(lo,hi,k):
                if sample(c,t,p,s,lo,hi,8,nd):stats[0]+=1;stats[1]=max(stats[1],k);return True
                if k==limit:
                    bad.append((t,p,s,float(lo),float(hi)));return False
                m=(lo+hi)/2
                from fractions import Fraction
                best=m.limit_denominator(32)
                if lo<best<hi and min(best-lo,hi-best)>(hi-lo)/10: m=best
                return tree(lo,m,k+1) and tree(m,hi,k+1)
            tree(Q(0),Q(1),0)
    print(str(c),stats,bad,flush=True)
if __name__=='__main__':
    import sys
    run(Q(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))

