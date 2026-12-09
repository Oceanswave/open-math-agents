"""Trace normalized Stern angles from 2-adic numerator/denominator data."""
from fractions import Fraction as Q
from math import gcd,isqrt
from generate_fan_threshold_certificates import table

def cylinder(r,e,L=70):
    c=(r-e)//2
    a,b,d,f=1,0,0,1
    bits=[]
    for _ in range(L):
        bit=c%2;bits.append(bit);c=(c+bit*r)//2
        if bit:b,f=a+b,d+f
        else:a,d=a+b,d+f
    return Q(d,a+d),Q(f,b+f),bits

def residual_bounds(node,angles,z,M):
    a,b,j=node
    def val(u):return (z+j*M)*u*u-b*u
    us=[a+b*th for th in angles]
    assert min(us)>=0
    vals=list(map(val,us))
    c=z+j*M
    if c:
        u=Q(b,2*c)
        if min(us)<u<max(us):vals.append(val(u))
    return min(vals),max(vals)

def ancestor_fail(r,e,k,depth=48,probe=2):
    l,h,bits=cylinder(r,e,depth+12)
    z,M=Q(r*e,1<<k),Q(r*r,1<<k)
    for A,B,C in table(Q(49,400),4,False,False,l,h):
        if A*z+B*M<C:return 'fan'
    left,right=(1,-1,-1),(0,1,1)
    def older(v,w):return (v[0]-w[0],v[1]-w[1],2*v[2]-w[2])
    def mid(v,w):return (v[0]+w[0],v[1]+w[1],Q(v[2]+w[2],2))
    for i,bit in enumerate(bits[:depth]):
        probes=[left,right]
        stack=[(left,right)]
        for j in range(min(i+1,probe)+1):
            new=[]
            for L,R in stack:
                x=mid(L,R);probes.append(x)
                new.extend([(L,x),(x,R)])
            stack=new
        for v in probes:
            lower,upper=residual_bounds(v,(l,h),z,M)
            if (v[2]>=0 and upper<Q(49,400)) or (upper<Q(49,400) and lower> -Q(49,400)):
                return i,v
        if bit:left=older(left,right)
        else:right=older(right,left)
    return None

def candidates(B):
    bands=[(1089,16384,13971,13973),(2113,4096,13981,13986)]
    for u,m,l,h in bands:
        cuts=table(Q(49,400),4,False,False,Q(l,16384),Q(h,16384))
        for k in range((B*B).bit_length()):
            N=1<<k
            lo=isqrt(121*N//100)+1
            hi=min(B,isqrt((63*N-1)//50))
            for r in range(lo+(lo%2==0),hi+1,2):
                E=39*r//400+1;upper=(41*r-1)//400
                for e in range(E+(u*r-E)%m,upper+1,m):
                    if gcd(e,r)==1 and all(A*r*e+B*r*r>=C*N for A,B,C in cuts):yield r,e,k

if __name__=='__main__':
    from collections import Counter
    import sys
    B=int(sys.argv[1]) if len(sys.argv)>1 else 100000
    tally=Counter();survived=[]
    for r,e,k in candidates(B):
        failure=ancestor_fail(r,e,k)
        if failure is None:survived.append((r,e,k))
        tally[failure[0] if isinstance(failure,tuple) else failure]+=1
    print(tally,'survivors',survived[:20],flush=True)
