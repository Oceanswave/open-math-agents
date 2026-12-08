"""Independently check both endpoint offsets, unique child inheritance and the denominator area bound."""
from fractions import Fraction
from itertools import pairwise


def visit(a,b,c,d,i,M,offset,height):
    left=i*b+offset*b-M*a
    right=M*c-(i+1+offset)*d
    assert b*c-a*d==1
    if min(left,right)<=0:
        return 0
    assert M==b*d+d*left+b*right
    assert b*d+b+d<=M
    assert Fraction(a,b)<Fraction(i+offset,M)<Fraction(i+offset+1,M)<Fraction(c,d)
    if height==0:
        return 1
    middle=(2*i+1+2*offset)*(b+d)-2*M*(a+c)
    assert middle==2*(left-right)+b-d
    if middle==0:
        return 1
    lo=visit(a,b,a+c,b+d,2*i,2*M,2*offset,height-1)
    hi=visit(a+c,b+d,c,d,2*i+1,2*M,2*offset,height-1)
    assert (lo>0)!=(hi>0)
    return 1+lo+hi


def verify():
    count=0
    # Shifted dyadic grids supply actual trapping intervals for exercising the recursion.
    for power in range(3,13):
        M=1<<power
        for d in range(1,min(M,25)):
            for shift in (1,M//(2*d),M//(3*d)):
                count+=visit(0,1,1,d,0,M,shift,12)
    assert count>5000
    print(f"{count:,} individual trapping intervals checked on shifted test grids.")


if __name__=='__main__':
    verify()

