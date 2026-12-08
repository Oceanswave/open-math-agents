"""Integer replay for the two directional prefix tests and rational exclusion."""
from math import gcd
from fractions import Fraction as Q
from functools import cache

@cache
def factor(q):
    a,b=1,1
    d=0
    while b<q:
        a,b=b,a+b
        d+=1
    m=max(0,2*q.bit_length()-d)
    return (m+2*(m+4).bit_length()+8)*q

def clears(M,i,p,q):
    k=factor(q)
    return M+k*i*q<=k*M*p or M+k*M*p<=k*(i+1)*q

def exclusions(n,i):
    M=1<<n
    for q in range(1,n+1):
        # A failure requires both dyadic endpoints strictly inside the gap.
        # In particular |i*q/M-p|<1/k or |i*q/M-p|<q/M+1/k.
        a=i*q//M
        for p in (a,a+1):
            if 5*q<12*p and 7*p<3*q and gcd(p,q)==1 and not clears(M,i,p,q):
                return False
    return True

# Compare the integer test directly with the closed interval and the open gap.
tests=failures=0
for q in range(2,161):
    for p in range(5*q//12+1,(3*q-1)//7+1):
        if gcd(p,q)>1: continue
        rad=Q(1,factor(q)*q)
        for n in (6,10,15,21):
            M=1<<n
            for i in range(M*p//q-3,M*p//q+4):
                exact=(Q(i,M)<=Q(p,q)-rad or Q(i+1,M)>=Q(p,q)+rad)
                assert clears(M,i,p,q)==exact
                tests+=1
                failures+=not exact

cells=[(0,0,1,1,1,True,True)]
maxlive=0
snap=[]
for n in range(1,513):
    M=1<<n
    out=[]
    for j,a,b,c,d,L,R in cells:
        for i,A,B,C,D in ((2*j,a,b,a+c,b+d),(2*j+1,a+c,b+d,c,d)):
            if 5*M>12*(i+1) or 7*i>3*M or A*M>(i+1)*B or i*D>C*M:
                continue
            assert B*C-A*D==1
            if n>=4 and (n-4)%3==0:
                e=(n-4)//3
                suffix=i% (1<<(n-e))
                if suffix==0 or suffix+1==1<<(n-e):continue
            left=L and (n<16 or M<=2*B*(B+D))
            right=R and (n<16 or M<=2*D*(B+D))
            if (left or right) and exclusions(n,i):
                out.append((i,A,B,C,D,left,right))
    cells=out
    maxlive=max(maxlive,len(cells))
    lo=min(i for i,*_,left,right in cells if left)
    hi=max(i for i,*_,left,right in cells if right)
    assert lo<=hi
    if n in (16,32,64,128,256,512):
        snap.append((n,sum(x[-2] for x in cells),sum(x[-1] for x in cells),n-(lo^hi).bit_length()))
assert failures and snap[-1][-1]>=500
print(f"{tests:,} rational comparisons ({failures:,} failed), peak {maxlive} live cells. (depth, left, right, shared bits): {snap}")

