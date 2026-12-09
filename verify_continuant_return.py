"""Replay the rational local formula and the arithmetic rejection without Lean definitions."""
from fractions import Fraction as F
from math import gcd
from collections import Counter
from screen_continuant_phases import candidates,fails

def question(x):
    if x in (0,1):return x
    a,b=x.numerator,x.denominator-x.numerator
    index=0;length=0
    while a!=b:
        if a>b:
            count=(a-1)//b
            index=((index+1)<<count)-1
            a-=count*b
        else:
            count=(b-1)//a
            index<<=count
            b-=count*a
        length+=count
    return F(2*index+1,1<<(length+1))

def check():
    edges=[(F(0),F(1))];exact=0
    for n in range(1,11):
        new=[]
        for j,(l,h) in enumerate(edges):
            x=F(l.numerator+h.numerator,l.denominator+h.denominator)
            y=F(2*j+1,1<<n)
            assert question(x)==y
            for v in (l,h):
                q=x.denominator;d=v.denominator
                for top,bot in ((1,8),(2,7),(3,5),(9,10),(1,1)):
                    t=F(top,bot)
                    z=x+(t if v>x else -t)/q**2
                    assert abs(question(z)-y)*(1<<n)==question(t/(1+t*(1-F(d,q))))
                    exact+=1
            new.extend(((l,x),(x,h)))
        edges=new
    assert question(F(242,1967))==F(261057,33554432)
    tested=0;hist=Counter()
    for m,r,e,k in candidates(10**14):
        assert 2147483647*e+69273665*r==m*(1<<67)
        n=352
        index=((e*pow(r,-1,1<<(n+1)))%(1<<(n+1))-1)//2
        a=b=1
        for j in range(n):
            if index>>j&1:b+=a
            else:a+=b
        assert 49*b*b+400*a*b>=50+(504<<(n+1))
        at=fails(r,e,352)
        assert at is not None
        hist[at]+=1
        tested+=1
    assert tested==1347 and max(hist)==215
    print(f'Checked {exact:,} endpoint modulus identities. All {tested:,} arithmetic candidates through 10^14 fail the continuant inequality, the last by bit {max(hist)}.')
if __name__=='__main__':check()
