"""Screen angular intervals by the signed residual on each earlier vertex."""
from fractions import Fraction as F
from collections import Counter
from generate_full_history_cover import subtract,middle
from functools import lru_cache
import argparse

@lru_cache(maxsize=10000)
def probes(L,R,age):
    vs=[L,R]
    queue=[(L,R)]
    for m in range(3):
        expanded=[]
        for a,b in queue:
            v=middle(a,b)
            vs.append(v)
            expanded.extend([(a,v),(v,b)])
        queue=expanded
    return vs

def search(c,band,horizon,limit=50000):
    stats=Counter();surv=[]
    def kill(v,lo,hi,sg):
        a,h,j=v
        x=a+h*lo;y=a+h*hi
        small=max(0,min(x,y));big=max(0,max(x,y))
        # Same explicit bounds as the Lean signedCut check.
        best=((c if sg<0 else F(1,8))*max(sg*big**2,sg*small**2)
              +(F(121,100) if sg*j<0 else F(63,50))*max(sg*j*big**2,sg*j*small**2))
        return best<c+min(sg*h*small,sg*h*big)
    def visit(L,R,lo,hi,history,age):
        if len(surv)>=limit:return
        stats['nodes']+=1
        endpointVars=probes(L,R,age)
        hist=[(v,v[2]>=0 and (i<2 or (i<3 and age>0) or (i<5 and age>1) or age>2)) for i,v in enumerate(endpointVars)]
        # Descendant paths up to two steps, at age>=3 all have their side constraint.
        earlier=history+hist
        for v,oriented in reversed(earlier):
            if kill(v,lo,hi,1) and (oriented or kill(v,lo,hi,-1)):
                stats['cut']+=1;return
        if age>horizon:
            surv.append([age,lo,hi]);return
        X,Y=subtract(L,R),subtract(R,L)
        m=F(R[0]-L[0],L[1]-R[1])
        if lo<m:visit(X,R,lo,min(hi,m),earlier,age+1)
        if m<hi:visit(L,Y,max(lo,m),hi,earlier,age+1)
    visit((1,-1,-1),(0,1,1),*band,[],1)
    return stats,surv

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('depth',type=int)
    parser.add_argument('--limit',type=int,default=100)
    args=parser.parse_args()
    for band in [(F(13971,16384),F(13973,16384)),(F(13981,16384),F(13986,16384))]:
        stats,surv=search(F(49,400),band,args.depth,args.limit)
        print('band',band,stats,len(surv),[(float(a),float(b)) for _,a,b in surv[:8]],flush=True)
