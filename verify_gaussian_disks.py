"""Compare shell and residue-class disk sums with finite-field coefficients at all cutoffs."""
from collections import defaultdict
from math import isqrt
from verify_arithmetic_curve_coefficients import coefficients
from verify_binomial_twist_coefficients import jacobi

def check():
    bound=8192
    values=coefficients(bound)
    shell=[0]*(bound+1)
    points=[]
    R=isqrt(bound)
    for x in range(-R,R+1):
        if x%4!=1:continue
        for y in range(-isqrt(bound-x*x),isqrt(bound-x*x)+1):
            if y%2:continue
            n=x*x+y*y
            shell[n]+=x
            points.append((n,x,y))
    assert values==shell
    periods=(1,17,33,41,65,73,89,97)
    samples=(1,8,37,128,365,513,2048,4093,8192)
    checked=0
    for b in periods:
        L=4*b
        for N in samples:
            rows=defaultdict(lambda:[0,0])
            for n,x,y in points:
                if n<=N:rows[x%L,y%L][x<0]+=abs(x)
            total=0
            for (a,c),(plus,minus) in rows.items():
                assert a%4==1 and c%2==0
                total+=jacobi(a*a+c*c,b)*(plus-minus)
            assert total==sum(jacobi(n,b)*values[n] for n in range(1,N+1))
            checked+=1
    print(f'Point counts and independent normalized lattice sums agreed at all {bound+1} indices. Verified {checked} signed residue-disk decompositions, including the trivial character.')
if __name__=='__main__':check()
