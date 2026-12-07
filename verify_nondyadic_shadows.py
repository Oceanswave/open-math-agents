"""Independent integer check of the rational binary cells and displacement bounds."""
from math import gcd

def farey_image(p, q):
    l, r = p, q-p
    bits = []
    while l != r:
        if l < r:
            r -= l
            bits.append(0)
        else:
            l -= r
            bits.append(1)
    u, M = 1, 2
    for bit in reversed(bits):
        u += bit*M
        M *= 2
    return u, M

def check(limit=255):
    count=0
    for q in range(3,limit+1):
        if q & (q-1)==0:
            continue
        e=max(4,q.bit_length()); n=e*e; M=1<<n
        for p in range(1,q):
            if gcd(p,q)!=1:
                continue
            j=(M*p)//q
            a,b,c,d=0,1,1,1
            for i in range(n-1,-1,-1):
                if j>>i & 1:
                    a,b=a+c,b+d
                else:
                    c,d=a+c,b+d
            assert b*c-a*d==1 and min(b,d)>=1<<e
            assert a*M>(j+1)*b or j*d>M*c
            u,Q=farey_image(p,q)
            assert abs(u*q-p*Q)*M>=Q
            count+=1
    print(f'Checked {count} reduced nondyadic rationals through denominator {limit}, including both endpoints of every Farey cell and the exact dyadic image.')
if __name__=='__main__':check()

