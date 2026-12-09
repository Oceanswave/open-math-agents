"""Enumerate rational points in a height box and follow exact group doublings."""
from fractions import Fraction as F
from math import gcd,isqrt
from verify_square_doubling import v2

def double(n,x,y):
    m=(3*x*x-n*n)/(2*y)
    z=m*m-2*x
    w=m*(x-z)-y
    assert z==((x*x+n*n)/(2*y))**2 and w*w==z*(z*z-n*n)
    return z,w

def main():
    cases=negative=steps=curves=0
    for n in range(1,121):
        if v2(F(n))%2==0:continue
        curves+=1
        assert {x for x in range(-n-1,n+2) if x*(x*x-n*n)==0}=={-n,0,n}
        for q in range(1,10):
            for p in range(-600,601):
                if gcd(abs(p),q)!=1:continue
                t=p*(p*p-n*n*q**4)
                if t<=0 or isqrt(t)**2!=t:continue
                for sign in (-1,1):
                    x,y=F(p,q*q),F(sign*isqrt(t),q**3)
                    assert y*y==x*(x*x-n*n)
                    negative+=x<0;cases+=1
                    for i in range(4):
                        z,w=double(n,x,y)
                        assert z>0 and w and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
                        if v2(x)!=v2(F(n)):
                            assert v2(z)==min(2*v2(x),2*v2(F(n)))-v2(x)-2
                        if i:assert v2(z)<=v2(x)-2
                        x,y=z,w;steps+=1
    assert negative>0 and cases>100
    print(f'{curves} twists, {cases} nonzero-ordinate rational points ({negative} with negative abscissa), {steps} exact group doublings.')
if __name__=='__main__':main()

