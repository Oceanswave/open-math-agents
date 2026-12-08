from fractions import Fraction as Q
from pathlib import Path
import re


def check_line(t,opp,six,lo,hi,i):
    c=Q(509,4096)
    if i==0:return (1,0,c)
    if i==1:return (0,1,0)
    if i==3:
        a,b=1-hi,1-lo
        return (-a*a,b*b,a+c) if opp else (b*b,-a*a,c-b)
    k=t if i==2 else 6 if i==4 else i-5
    assert i in (2,4) or 0<=k<t
    positive=i>=5 or (i==4 and six)
    u,v=lo+k,hi+k
    return (v*v,v*v/2**k,u+c) if positive else (-u*u,-u*u/2**k,c-v)


def replay(src):
    total=0
    maxdepth=0
    for t,p,s,tree in re.findall(r'private def fanTree(\d)([01])([01]):IntervalCertificate:=(.*)',src):
        t,p,s=map(int,(t,p,s))
        tokens=iter(re.findall(r'split|leaf|\d+',tree))
        def verify(lo,hi,depth):
            nonlocal total,maxdepth
            node=next(tokens)
            if node=='split':
                mid=(lo+hi)/2
                verify(lo,mid,depth+1)
                verify(mid,hi,depth+1)
                return
            assert node=='leaf'
            v=[check_line(t,p,s,lo,hi,int(next(tokens))) for _ in range(3)]
            a=[v[(j+1)%3][0]*v[(j+2)%3][1]-v[(j+2)%3][0]*v[(j+1)%3][1] for j in range(3)]
            assert min(a)>=0
            assert sum(x*y[0] for x,y in zip(a,v))==sum(x*y[1] for x,y in zip(a,v))==0
            assert sum(x*y[2] for x,y in zip(a,v))>0
            total+=1
            maxdepth=max(maxdepth,depth)
        verify(Q(0),Q(1),0)
        assert next(tokens,None) is None
    assert (total,maxdepth)==(281,11)
    return total


def check():
    src=Path(__file__).with_name('CertifiedFirstFanTrees.lean').read_text()
    total=replay(src)
    c=Q(1017,8192)
    a,z,M=Q(1693,2000),Q(1241459,10**7),Q(12304461,10**7)
    def F(a,z,k):
        u=a+k
        return u*u*(z+M/2**k)-u
    assert z>=c and F(a,z,4)<=-c and all(F(a,z,k)>=c for k in range(4))
    assert min(abs(F(b,w,k)) for b,w in [(a,z),(1-a,-z)] for k in range(100))>=c
    assert 20*(20*z-1)>c and M/2**20<z and c<1
    print(total,'exact interval leaves checked. Comparison parameters verified on 100 levels with uniform tail estimates.')


if __name__=='__main__':
    check()

