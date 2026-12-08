"""Exact tangent doubling from rational right triangles of odd 2-adic area valuation."""
from fractions import Fraction as F
from math import gcd

def v2(n):
    assert n
    z=abs(n.numerator);d=n.denominator
    return (z&-z).bit_length()-(d&-d).bit_length()

def main():
    triangles=steps=0
    for m in range(2,26):
        for n in range(1,m):
            if gcd(m,n)>1 or (m-n)%2==0:continue
            for scale in (F(1),F(2,3),F(3,8)):
                a=scale*(m*m-n*n);b=scale*(2*m*n);k=scale*(m*m+n*n)
                N=a*b/2
                if v2(N)%2==0:continue
                x=(k/2)**2;y=k*(a*a-b*b)/8
                triangles+=1
                for _ in range(4):
                    assert x>0 and y*y==x*(x*x-N*N) and y and v2(x)%2==0
                    slope=(3*x*x-N*N)/(2*y)
                    z=((x*x+N*N)/(2*y))**2
                    assert z==slope*slope-2*x
                    w=slope*(z-x)+y
                    assert w*w==z*(z*z-N*N)
                    assert v2(z)==min(2*v2(x),2*v2(N))-2-v2(x)<=v2(x)-2
                    x,y=z,w;steps+=1
    print(f'{triangles} rational triangles and {steps} exact curve doublings, each dropping the 2-adic valuation of the abscissa by at least two.')
if __name__=='__main__':main()
