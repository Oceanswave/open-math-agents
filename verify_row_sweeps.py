"""Compare the adjacent-vertex criterion against reachable states of one fixed Farey row."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as Q
from verify_arithmetic_split import cell

def row(h):
    vals=[Q(0),Q(1)]
    for _ in range(h):
        out=[]
        for l,r in zip(vals,vals[1:]):
            out.extend([l,Q(l.numerator+r.numerator,l.denominator+r.denominator)])
        vals=out+[Q(1)]
    return vals

class LazyRow:
    def __init__(self,h):self.h=h
    def __len__(self):return (1<<self.h)+1
    def __getitem__(self,j):
        if j==(1<<self.h):return Q(1)
        a,b,_,_=cell(self.h,j);return Q(a,b)

def endpoint(V,x,down):
    M=len(V)-1; p=x.numerator;q=x.denominator
    if down:
        j=(M*p-1)//q
        return 0<=j<=M and x<V[j]
    j=M*p//q+1
    return 0<=j<=M and V[j]<x

def near(V,x,y,down):
    if (x<y if down else y<x):return True
    if not endpoint(V,x,down):return False
    M=len(V)-1;l,r=sorted([M*x,M*y])
    for m in range(-((-l.numerator)//l.denominator),r.numerator//r.denominator+1):
        if down:
            if m==0 or V[m-1]<=Q(m,M):return False
        else:
            if m==M or Q(m,M)<=V[m+1]:return False
    return True

def reached(V,x,y,down):
    # At each step take the least attainable next ordinate in the chosen direction.
    M=len(V)-1;steps=0
    while x>=y if down else x<=y:
        j=bisect_right(V,x) if down else bisect_left(V,x)-1
        if not 0<=j<=M:return None
        nxt=Q(j,M)
        if (nxt>=x if down else nxt<=x):return None
        x=nxt;steps+=1
        assert steps<=M+1
    return steps

def graph(V,x,y,down):
    # Enumerate all successors, including steps that move away from the goal.
    M=len(V)-1;sign=(lambda p,q:p<q) if down else (lambda p,q:q<p)
    states={x};seen=set()
    while states:
        if any(sign(z,y) for z in states):return True
        seen.update(states)
        states={Q(j,M) for j,v in enumerate(V) if any(sign(z,v) for z in states)}-seen
    return False

def main():
    rows=[row(h) for h in range(15)]
    grid=sorted({Q(p,q) for q in range(1,14) for p in range(q+1)})
    full=[Q(j,11) for j in range(12)]
    checks=small=passed=0;maxsteps=0
    for x in grid:
        for y in grid:
            for down in (False,True):
                prev=False
                for h in range(9):
                    V=rows[h];v=near(V,x,y,down);k=reached(V,x,y,down)
                    assert v==(k is not None) and (not prev or v)
                    prev=v;checks+=1;passed+=v
                    maxsteps=max(maxsteps,k or 0)
    for h in range(6):
        for x in full:
            for y in full:
                for d in (0,1):
                    assert near(rows[h],x,y,d)==graph(rows[h],x,y,d);small+=1
    candidates=[(5,13),(9,215),(10,430),(14,6887),(16,27549)];first=[]
    for n,i in candidates:
        M=1<<n;a,b,c,d=cell(n,i);x=Q(2*i+1,2*M)
        l=max(Q(5,12),Q(i,M),Q(a,b));r=min(Q(3,7),Q(i+1,M),Q(c,d))
        tests=[(x,l,True),(x,r,False),(l,x,False),(r,x,True)]
        for h in range(45):
            V=rows[h] if h<len(rows) else LazyRow(h)
            ks=[k for u,v,down in tests if (k:=reached(V,u,v,down)) is not None]
            assert bool(ks)==any(near(V,*req) for req in tests)
            if ks:
                first.append((n,i,h,min(ks)));break
        else:first.append((n,i,None,None))
    assert all(h is not None for _,_,h,_ in first)
    print(f'{checks:,} neighboring-row comparisons matched greedy reachability, {passed:,} positive, longest shortest witness {maxsteps} steps. {small:,} also matched exhaustive graph search. First successful rows for the five split candidates (n, i, row, steps): {first}.')
if __name__=='__main__':main()

