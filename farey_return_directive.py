"""Compute the return-word trace recursion using exact integers, with its Fricke and parity invariants."""
from fractions import Fraction
from math import gcd
import sys
try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer=int


def product(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def cycle(s):
    w=(1,0,0,1)
    for bit in s:
        w=product(w,(1,1,0,1) if bit=='0' else (1,0,1,1))
    return w


def trace(w):
    return w[0]+w[3]


def directive(limit):
    P,Q=cycle('01111'),cycle('011111')
    x,y,z=map(Integer,(trace(P),trace(Q),trace(product(P,Q))))
    m,n,i,j=5,6,1,1
    seen=set()
    while min(m,n)<=limit:
        assert x*x+y*y+z*z-x*y*z==5
        assert (x%2,y%2,z%2)==(1-m%2,1-n%2,1-(m+n)%2)
        assert (x*x>=2**m+8 or (m==5 and x==6)) and y*y<2**n and abs(i*n-j*m)==1 and gcd(m,n)==1
        seen.add((m,n))
        yield m,n,i,j,z*z>=(Integer(1)<<(m+n))+8
        if z*z<(Integer(1)<<(m+n)):
            n,j,y,z=m+n,i+j,z,x*z-y
        else:
            assert z*z>=(Integer(1)<<(m+n))+8
            m,i,x,z=m+n,i+j,z,y*z-x
    if limit>=1000:
        assert (31,36) in seen or (36,31) in seen
        assert (413,635) in seen or (635,413) in seen


if __name__=='__main__':
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
    entries=list(directive(bound))
    m,n,i,j,_=entries[-1]
    ends=sorted([Fraction(i,m),Fraction(j,n)])
    print(f"{len(entries)} trace decisions, last lengths {m} and {n}, frequency interval [{ends[0]}, {ends[1]}], width {ends[1]-ends[0]}.")

