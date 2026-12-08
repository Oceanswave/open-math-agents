"""Find and verify two directional interval chains using exact rational arithmetic."""
from bisect import bisect_left
from fractions import Fraction as F
from hashlib import sha256
from argparse import ArgumentParser
from verify_forbidden_covers import farey_image
L,R = F(5,12),F(3,7)

def arcs(r,y,Q,side):
    yield min(r,y),max(r,y),'d',r
    q=r.denominator
    if Q<q and side and r<y:
        yield r-F(1,q*q),r,'r',r
    if Q<q and not side and y<r:
        yield r,r+F(1,q*q),'l',r

class IntervalUnion:
    def __init__(self):
        self.starts=[]
        self.ends=[]
    def insert(self,a,b):
        if b<=a:return
        i=bisect_left(self.starts,a)
        if i and a<self.ends[i-1]:
            i-=1
            a=self.starts[i]
        j=i
        while j<len(self.starts) and self.starts[j]<b:
            b=max(b,self.ends[j]);j+=1
        self.starts[i:j]=[a]
        self.ends[i:j]=[b]
    def contains(self,a,b):
        i=bisect_left(self.starts,a)-1
        return 0<=i and b<self.ends[i]

def chain(rows):
    end=L
    k=0; result=[]
    while end<=R:
        reach=end;which=None
        while k<len(rows) and rows[k][0]<end:
            if reach<rows[k][1]:
                reach=rows[k][1];which=rows[k][2:]
            k+=1
        assert which
        result.append(which);end=reach
    return result

def build(Q):
    fl,fr=(F(*farey_image(x.numerator,x.denominator)) for x in (L,R))
    cells=[(L,R,fl,fr)]
    rows=[[],[]]
    merged=[IntervalUnion(),IntervalUnion()]
    def insert(r,y):
        for side in (False,True):
            for arc in arcs(r,y,Q,side):
                rows[side].append(arc)
                merged[side].insert(*arc[:2])
    insert(L,fl);insert(R,fr)
    depth=0
    while cells:
        if all(comp.contains(L,R) for comp in merged):
            return depth,[chain(sorted(s)) for s in rows]
        nxt=[]
        for a,b,fa,fb in cells:
            if all(comp.contains(a,b) for comp in merged):continue
            r=F(a.numerator+b.numerator,a.denominator+b.denominator)
            y=(fa+fb)/2
            insert(r,y)
            nxt.extend(((a,r,fa,y),(r,b,y,fb)))
        cells=nxt;depth+=1
    raise AssertionError('closed seed was not covered')

def verify(Q,side,chain_):
    end=L
    for kind,r in chain_:
        y=F(*farey_image(r.numerator,r.denominator))
        eligible=[(a,b) for a,b,k,_ in arcs(r,y,Q,side) if k==kind]
        assert len(eligible)==1
        a,b=eligible[0]
        assert a<end<b
        end=b
    assert R<end
    raw=''.join(f'{kind} {r.numerator}/{r.denominator}\n' for kind,r in chain_).encode()
    return len(chain_),sum(k!='d' for k,r in chain_),sha256(raw).hexdigest()

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--powers',default='0,4,8,16,32')
    args=parser.parse_args()
    for k in map(int,args.powers.split(',')):
        Q=1<<k
        depth,chains=build(Q)
        print(k,depth,*verify(Q,False,chains[0]),*verify(Q,True,chains[1]),flush=True)

