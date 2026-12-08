"""Certify exclusion of a palindrome by exchanging two pairs of adjacent binary digits."""
from farey_return_directive import cycle,product,directive
from itertools import product as pairs
from math import comb
from sys import argv
from fractions import Fraction


def mulv(M,v):
    a,b,c,d=M
    x,y=v
    return a*x+b*y,c*x+d*y


def pairing(v,w):
    return v[0]*w[0]+v[1]*w[1]


def Q(v,w):
    x,y=v
    X,Y=w
    return 2*x*X+3*x*Y+3*y*X+2*y*Y


def columns(G):
    a,b,c,d=G
    return (a,c),(b,d)


def certify(V,S,T,L,context,up):
    # context is the h digits immediately after the last adjacent pair.
    # Reversal fixes V and exchanges the two end pairs. The two external
    # contexts are mirror images, as implied by the shorter forbidden words.
    U=cycle(context)
    cols=columns(U)
    rows=[(y,x) for x,y in cols]
    VT=product(V,T)
    M=product(product(S,V),S)
    N=product(product(T,V),T)
    # Evaluate the multilinear polarization. Positivity on all corners
    # implies positivity on the cones, independently of either continuation.
    for row in rows:
        for v,w,z in pairs(cols,repeat=3):
            v1,w1=mulv(VT,v),mulv(VT,w)
            first=Q(v1,w1)*pairing(row,mulv(M,z))
            other=(1<<L)*Q(v,w)*pairing(row,mulv(N,z))
            if (first<=other if up else first>=other):
                return False
    return True


def evaluate(limit):
    for m,n,i,j,up in directive(limit):
        L=m+n
        if L>limit:
            break
        k=i+j
        char=lambda h:'0' if (h+1)*k//L>h*k//L else '1'
        center=''.join(char(h) for h in range(1,L-1))
        digit='0' if up else '1'
        # The forced extension of digit+center+digit has length m-1
        # or n-1. Once its first digit completes the second pair, the
        # subsequent digits agree with the characteristic palindrome.
        cap=(m if up else n)-2
        S,T=(cycle('10'),cycle('01')) if up else (cycle('01'),cycle('10'))
        V=cycle(center)
        lo,hi=-1,1
        test=lambda h:certify(V,S,T,L,center[:h],up)
        while hi<cap and not test(hi):
            lo,hi=hi,min(2*hi,cap)
        if hi<=cap and test(hi):
            while hi>lo+1:
                mid=(hi+lo)//2
                if test(mid):
                    hi=mid
                else:
                    lo=mid
            print(L,digit,'needs',hi,'of',cap,flush=True)
            yield L,hi,cap
        else:
            print(L,digit,'no certificate through',cap,flush=True)
            yield L,None,cap


if __name__=='__main__':
    list(evaluate(int(argv[1]) if len(argv)>1 else 3000))

