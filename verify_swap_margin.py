"""Evaluate the two-swap trace margin using only integer arithmetic."""
from fractions import Fraction
from math import gcd
from itertools import product

def multiply(p,q):
    a,b,c,d=p
    e,f,g,h=q
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def matrix(word):
    a,b,c,d=1,0,0,1
    for digit in word:
        if digit=='0':
            b,d=a+b,c+d
        else:
            a,c=a+b,c+d
    return a,b,c,d

def times(m,v):
    a,b,c,d=m
    return a*v[0]+b*v[1],c*v[0]+d*v[1]

def form(u):
    x,y=u
    return x*x+3*x*y+y*y

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def enough(trace,length,area,above):
    if area==0:
        return False
    num,den=(area+1)**4,area**4
    if above:
        u,v=(1<<length)*num,den
        return u*v*trace**2>(u+v)**2
    u,v=(1<<length)*den,num
    return u>=v and u*v*trace**2<(u+v)**2

def cases(limit):
    m,n,i,j,x,y,z=5,6,1,1,6,7,40
    while m+n<=limit:
        L=m+n;k=i+j
        assert x*x+y*y+z*z-x*y*z==5 and gcd(k,L)==1
        up=z*z>(1<<L)
        v=''.join('0' if (h+1)*k//L>h*k//L else '1' for h in range(1,L-1))
        assert v==v[::-1]
        yield L,v,z,up,(m if up else n)-2
        if up:
            m,i,x,z=m+n,k,z,y*z-x
        else:
            n,j,y,z=m+n,k,z,x*z-y

def verify(limit=16000):
    rows=[]
    for L,center,trace,up,cap in cases(limit):
        S,T=(matrix('10'),matrix('01')) if up else (matrix('01'),matrix('10'))
        V=matrix(center);W=multiply(V,T)
        assert W[0]+W[3]==trace and W[0]*W[3]-W[1]*W[2]==1
        lo,hi=-1,min(cap,1)
        def test(h):
            a,b,c,d=matrix(center[:h])
            assert a*d-b*c==1
            return enough(trace,L,b*c,up)
        while hi<cap and not test(hi):
            lo,hi=hi,min(2*hi,cap)
        if not test(hi):
            rows.append((L,None,cap));continue
        while hi-lo>1:
            mid=(lo+hi)//2
            if test(mid):hi=mid
            else:lo=mid
        if hi>0:assert not test(hi-1)
        H=matrix(center[:hi]);M=multiply(multiply(S,V),S);N=multiply(multiply(T,V),T)
        for a,b in product(((1,0),(0,1),(1,1),(2,7),(5,2)),repeat=2):
            u=times(H,a);l=times(H,b)[::-1]
            lhs=form(times(W,u))*dot(l,times(M,u))
            rhs=(1<<L)*form(u)*dot(l,times(N,u))
            assert lhs>rhs if up else lhs<rhs
        rows.append((L,hi,cap))
    return rows

if __name__=='__main__':
    rows=verify()
    assert len(rows)>15
    print('length, sufficient prefix length, available length')
    for L,h,cap in rows:
        print(L,h,cap)
    print(sum(h is not None for _,h,_ in rows),'of',len(rows),'trace margins certified inside the available context')

