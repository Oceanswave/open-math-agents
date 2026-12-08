from itertools import product
from math import gcd

I = (1, 0, 0, 1)
D0 = (1, 1, 0, 1)
D1 = (1, 0, 1, 1)


def mul(A, B):
    a,c,b,d=A
    e,g,f,h=B
    return a*e+c*f,a*g+c*h,b*e+d*f,b*g+d*h


def word(num, den, start, length):
    matrix=I
    for i in range(length):
        same=(start+(i+1)*num)//den == (start+i*num)//den
        matrix=mul(matrix,D1 if same else D0)
    return matrix


def sign(x):
    return (x>0)-(x<0)


def compare_roots(P,Q):
    # Compare the positive roots for the two increasing projective maps.
    a,c,b,d=P
    A,C,B,D=Q
    slope=(A-D)*c-C*(a-d)
    constant=C*b-B*c
    if not slope:
        return sign(constant)
    numerator,denominator=-constant,slope
    if denominator<0:
        denominator,numerator=-denominator,-numerator
    side=1 if numerator<=0 else -sign(c*numerator**2+(a-d)*numerator*denominator-b*denominator**2)
    return sign(slope)*side


def verify():
    brackets=0
    periods=0
    for L in range(4,72):
        for k in range(1,L):
            if gcd(k,L)!=1:
                continue
            m=(-pow(k,-1,L))%L
            n=L-m
            a=(k*m+1)//L
            b=k-a
            if m<2:
                continue
            U,D=word(k,L,k,m),word(k,L,k-1,n)
            assert U==word(a,m,a-1,m) and D==word(b,n,b,n)
            assert mul(U,D)==word(k,L,k,L)
            assert mul(D,U)==word(k,L,k-1,L)
            tr=lambda M:M[0]+M[3]
            x,y,z=tr(U),tr(D),tr(mul(U,D))
            assert (x,y,z)==(tr(word(a,m,0,m)),tr(word(b,n,0,n)),tr(word(k,L,0,L)))
            assert x*x+y*y+z*z-x*y*z==5
            brackets+=1
            if min(x,y)<4:
                continue
            assert min(*U,*D)>0
            for labels in product((U,D),repeat=6):
                P=I
                for W in labels:
                    P=mul(P,W)
                assert compare_roots(P,U)*compare_roots(P,D)<=0
                periods+=1
    print(f'Checked {brackets} Farey pairs, both orders of every mixed product, and {periods} exact comparisons of periodic eigenrays.')


if __name__=='__main__':
    verify()

