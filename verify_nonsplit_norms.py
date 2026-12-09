"""Check additive Fourier coefficients in cyclotomic rings, including nonsplit moduli."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt
from verify_accelerated_twists import compute,S
from verify_even_twist_symbols import ch
@cache
def factors(b):
    n=b;p=2;out=[]
    while p*p<=n:
        if n%p==0:
            n//=p;assert n%p
            out.append(p)
        p+=1
    if n>1:out.append(n)
    return out
def chi(k,b):
    x=1
    for p in factors(b):x*=ch(k,p)
    return x
@cache
def cyclo(n):
    t=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:continue
        f=cyclo(d);q=[0]*(len(t)-len(f)+1)
        for i in reversed(range(len(q))):
            q[i]=t[i+len(f)-1]
            for j,v in enumerate(f):t[i+j]-=q[i]*v
        assert not any(t);t=q
    return t
total=0
for b in [3,7,11,15,19,21,33,35,39,55,57,69,77,93,105]:
    W=[(x,y,chi(x*x+y*y,b)) for x in range(b) for y in range(b)]
    assert all(h*h%b!=b-1 for h in range(b))
    f=cyclo(b)
    freq=range(b) if b<=21 else sorted({0,1,b-1,*factors(b),*range(0,b,max(1,b//9))})
    for i,j in product(freq,repeat=2):
        a=[0]*b
        for x,y,w in W:a[(i*x+j*y)%b]+=w
        a[0]-=b*chi(i*i+j*j,b)
        for k in range(len(a)-len(f),-1,-1):
            z=a[k+len(f)-1]
            for h,v in enumerate(f):a[k+h]-=z*v
        assert not any(a)
        total+=1
print(total,'Fourier coefficients checked by exact cyclotomic division over fifteen nonsplit rings')
for b in [21,33,57,69,77,93,129,133,141,161,177,201,209,213,217,237,249]:
    ps=factors(b);assert len(ps)==2 and all(p%4==3 for p in ps)
    l,u=compute(b,ps[0])
    print(b, 'positive' if l>0 else 'contains zero' if l<=0<=u else 'negative',float(Q(l,S)),float(Q(u,S)))
