"""Check the signed Fourier transform of the actual primary lattice classes in cyclotomic rings."""
from functools import cache
from itertools import product
from math import isqrt
@cache
def primes(n):
    out=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            n//=p
            if n%p==0:raise ValueError('square factor')
            out.append(p)
    if n>1:out.append(n)
    return tuple(out)
@cache
def chi(n,b):
    t=1
    for p in primes(b):
        s=pow(n%p,(p-1)//2,p)
        t*=0 if not s else 1 if s==1 else -1
    return t
@cache
def cyclo(n):
    poly=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:continue
        div=cyclo(d)
        quo=[0]*(len(poly)-len(div)+1)
        for i in reversed(range(len(quo))):
            k=quo[i]=poly[i+len(div)-1]
            for j,a in enumerate(div):poly[i+j]-=k*a
        assert not any(poly)
        poly=quo
    return poly
def verify(b):
    modulus=4*b
    assert b%4==3
    f=cyclo(modulus)
    points=[(4*u+1,2*v,chi(((4*u+1)**2+(2*v)**2)%b,b)) for u in range(b) for v in range(2*b)]
    F=range(modulus) if b<=11 else sorted({0,1,2,3,4,-1,-2,b,-b,2*b,4*b-1,*primes(b)})
    even=odd=0
    for i,j in product(F,repeat=2):
        poly=[0]*modulus
        for x,y,c in points:poly[(i*x+j*y)%modulus]+=c
        if j%2:odd+=1
        else:
            even+=1
            poly[(-i*b)%modulus]-=2*b*chi((i*i+j*j)%b,b)
        for k in range(modulus-len(f),-1,-1):
            q=poly[k+len(f)-1]
            if q:
                for j,a in enumerate(f):poly[k+j]-=a*q
        assert not any(poly),(b,i,j)
    return even,odd
if __name__=='__main__':
    counts=[verify(b) for b in (3,7,11,15,19,23,31,35,39,43,47,51,55,59,67,71,79,83)]
    e,o=map(sum,zip(*counts))
    print(len(counts),'negative-sign moduli;',e,'even-frequency transforms;',o,'odd-frequency cancellations;',e+o,'exact checks')
