"""Verify each reflection fiber and finite Abel identities by independent exact arithmetic."""
from fractions import Fraction
from collections import defaultdict
from math import isqrt
from verify_arithmetic_curve_coefficients import coefficients
from verify_binomial_twist_coefficients import jacobi

def main():
    limit=1024
    coeff=coefficients(limit)
    fibers=0
    sample=(0,1,3,13,64,129,255,1024)
    for b in (1,3,5,9,13,17,21,33):
        L=4*b
        for N in sample:
            positive=defaultdict(int)
            signed=defaultdict(int)
            for x in range(-isqrt(N),isqrt(N)+1):
                h=isqrt(N-x*x)
                for y in range(-h,h+1):
                    key=(x%L,y%L)
                    positive[key]+=max(x,0)
                    signed[key]+=x
            answer=0
            for a in range(L):
                for d in range(L):
                    difference=positive.get((a,d),0)-positive.get(((-a)%L,d),0)
                    assert difference==signed.get((a,d),0)
                    if a%4==1 and not d%2:
                        answer+=jacobi(a*a+d*d,b)*difference
                    fibers+=1
            assert answer==sum(coeff[k]*jacobi(k,b) for k in range(1,N+1))
        S=0;partial=Fraction(0);correction=Fraction(0)
        for k in range(1,limit+1):
            v=coeff[k]*jacobi(k,b)
            S+=v
            partial+=Fraction(v,k)
            assert partial==Fraction(S,k)+correction
            correction+=Fraction(S,k*(k+1))
    print(f'{fibers:,} residue fibers satisfied reflection, 64 signed sums agreed with the independent coefficients, and {8*limit:,} exact Abel identities held.')
if __name__=='__main__':main()
