"""Build rational secant covers independently and replay their strict inequalities."""
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
from hashlib import sha256

L,R = Q(5,12),Q(3,7)
def bracket(n):
    a,b,c,d,j,M = 520,1237,293,697,27549,65536
    for _ in range(n):
        if 2*M*(a+c)<=(2*j+1)*(b+d):
            c,d,j=a+c,b+d,2*j
        else:
            a,b,j=a+c,b+d,2*j+1
        M*=2
    return Q(j,M),Q(j+1,M)

@cache
def ordinate(r):
    # Stop after 160 bits. Monotonicity certifies both endpoints even when
    # the chosen rational has a very large final continued-fraction digit.
    p,q=r.numerator,r.denominator
    j=0
    for d in range(160):
        if p==0 or p==q:
            v=Q(j+(p==q),1<<d)
            return v,v
        j*=2
        if 2*p<=q:
            q-=p
        else:
            j+=1
            p,q=2*p-q,p
    return Q(j,1<<160),Q(j+1,1<<160)

def arc(C,m,r):
    yl,yh=ordinate(r)
    h=max(0,yl-r)+min(0,yh-r)
    a,b=sorted((r-h/(C-1),r+h/(C+1)))
    return max(a,r-Q(1,m+1)),min(b,r+Q(1,m+1))

def build(C,n,m):
    left,right=bracket(n)
    jobs=[(L,left),(right,R)]
    finished=[]
    while jobs:
        a,b=jobs.pop()
        r=(a+b)/2
        lo,hi=arc(C,m,r)
        if lo<a and b<hi:
            finished.append((a,b,r))
        else:
            assert (b-a).denominator.bit_length()<200
            jobs.extend([(a,r),(r,b)])
    return sorted(finished)

def check(C,n,m):
    leaves=build(C,n,m)
    low,high=bracket(n)
    at=L
    for a,b,r in leaves:
        if at==low:at=high
        assert a==at and a<b
        at=b
        lower,upper=ordinate(r)
        for v in (a,b):
            assert abs(r-v)<Q(1,m+1)
            assert max(Q(0),lower-v,v-upper)>C*abs(r-v)
    assert at==R
    raw=''.join(f'{a} {b} {r}\n' for a,b,r in leaves)
    return len(leaves),max(r.denominator.bit_length() for _,_,r in leaves),sha256(raw.encode()).hexdigest()

if __name__=='__main__':
    for n,m in [(0,0),(0,4096),(4,37),(16,4096),(64,4096),(128,8192)]:
        print(n,m,*check(Q(37),n,m),flush=True)
