"""Certified rational enclosures, the extremal word and the near-threshold example."""
from fractions import Fraction as F
from itertools import product
from math import sqrt,log2
def mm(X,Y):
    a,b,c,d=X;e,f,g,h=Y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def power(M,k):
    acc=(1,0,0,1)
    while k:
        if k&1:acc=mm(acc,M)
        k//=2
        if k:M=mm(M,M)
    return acc
def run():
    lo,hi=F(173205,100000),F(173206,100000)
    assert lo*lo<3<hi*hi
    al,ah=F(124544,100000),F(124546,100000)
    assert al**6<=2+lo<2+hi<=ah**6
    tl,th=F(3660,10000),F(3661,10000)
    ul,uh=F(8805,10000),F(8808,10000)
    vl,vh=F(6445,10000),F(6449,10000)
    assert tl<=(lo-1)/2<(hi-1)/2<=th
    assert ul<=(1+tl)/ah**2<(1+th)/al**2<=uh
    assert vl<=1/ah**2<1/al**2<=vh
    corners=[F(0),(1-uh)/(vh-th),F(1)]
    for p in corners:
        H=min(1+th*p,uh+vh*p)
        assert ah**2*H <= ul*(1+p)+vl
        assert ah**4*H <= 2+p+tl
        assert ah**5*H <= 3+p+tl
        assert ah**5*H <= ul*(3+p)+vl
    assert (2+lo)**1579>2**3000 and (2+hi)**10<2**19
    for n in range(1,9):
        for word in product((1,2,3),repeat=n):
            M=(1,0,0,1);score=0
            for r in word:M=mm((r,1,1,0),M);score+=min(2*r,5)
            # A rational lower approximation to the algebraic rate.
            assert al**score<=M[0]+M[1]
    ab=mm((1,1,1,0),(2,1,1,0))
    assert ab==(3,1,2,1)
    a,b,c,d=power(ab,1000000)
    q,p=a+b,c+d
    r=800042
    q,p=r*q+p,q
    N=3800042;R=1600079
    assert q*q<=1<<N and (R,N)==(2*r-5,3000000+r)
    th0=2-3/log2(2+sqrt(3))
    assert .421<th0<8/19 and th0<R/N<.4211
    print('Verified the cone inequalities and the 3,800,042-bit period. Threshold',th0,'period ratio',R/N)
if __name__=='__main__':run()

