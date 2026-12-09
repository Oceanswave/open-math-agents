"""Directed rational enclosures of 251 accelerated central sums, with a geometric tail."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
from verify_cusp_periods import c0,c1,exp_minus,floor,ceil,L as baseLo,U as baseHi,S as baseScale
from verify_even_twist_symbols import ch
S=1<<85
twists=json.loads((Path(__file__).resolve().parent/'even-twist-symbols.json').read_text())['twists']
bound=max(b for b,_,_ in twists)*48
a=[0]*(bound+1)
for x in range(-isqrt(bound),isqrt(bound)+1):
    if x%4!=1:continue
    for y in range(0,isqrt(bound-x*x)+1,2):
        a[x*x+y*y]+=x*(1 if y==0 else 2)
support=[(n,2*v) for n,v in enumerate(a) if v]
assert all(abs(v)<=n for n,v in enumerate(a))
def compute(b,p):
    lo=floor(S*exp_minus(c1/b,22)[0]);hi=ceil(S*exp_minus(c0/b,22)[1])
    assert 0<lo<=hi<S
    powers=[(S,S)]
    def gap(k):
        while len(powers)<=k:
            l,u=powers[-1]
            powers.append((l*lo//S,-(-u*hi//S)))
        return powers[k]
    chi=[ch(n,p)*(ch(n,b//p) if b!=p else 1) for n in range(b)]
    nmax=48*b;z=0;pl=pu=S
    lt=ut=0
    for n,A in support:
        if n>nmax:break
        k=A*chi[n%b]
        if not k:continue
        x,y=gap(n-z);pl=pl*x//S;pu=-(-pu*y//S);z=n
        lt+=(k*(pl if k>0 else pu))//n
        ut+=-((-k*(pu if k>0 else pl))//n)
    _,remainder=gap(nmax+1-z)
    # The full curve bound |a_n| <= n makes the remaining absolute sum
    # at most 2 r^(N+1)/(1-r). All integers here are scaled by S.
    tail=-((-2*pu*remainder)//(S-hi))
    return lt-tail,ut+tail
def checked_hypotheses():
    prime=lambda n:n>1 and all(n%d for d in range(2,isqrt(n)+1))
    for b,p,_ in twists:
        assert b%8==1 and prime(p) and b%p==0
        assert b==p or (b//p!=p and prime(b//p))
        assert any(h*h%b==b-1 for h in range(b))
        assert 2*((b+1)//2)%b==1
    print(len(twists),'squarefree moduli with both Fricke witnesses')
def fourier_check():
    # Compare integer coefficient polynomials modulo the cyclotomic polynomial.
    from functools import cache
    def rem(a,b):
        a=a[:]
        for i in range(len(a)-len(b),-1,-1):
            q=a[i+len(b)-1]
            for k,v in enumerate(b):a[i+k]-=q*v
        return a[:len(b)-1]
    @cache
    def cyclo(n):
        a=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d:continue
            f=cyclo(d);q=[0]*(len(a)-len(f)+1)
            for i in reversed(range(len(q))):
                q[i]=a[i+len(f)-1]
                for k,v in enumerate(f):a[i+k]-=q[i]*v
            assert not any(a)
            a=q
        return a
    count=0
    for b,p in [(5,5),(13,13),(17,17),(29,29),(65,5),(85,5)]:
        c=lambda v:ch(v,p)*(1 if p==b else ch(v,b//p))
        z=[(x,y,c(x*x+y*y)) for x in range(b) for y in range(b)]
        pairs=([(i,j) for i in range(b) for j in range(b)] if b<20 else
               [(i,j) for i in range(0,b,max(1,b//9)) for j in range(0,b,max(1,b//11))])
        for i,j in pairs:
            a=[0]*b
            for x,y,w in z:a[(i*x+j*y)%b]+=w
            a[0]-=b*c(i*i+j*j)
            assert not any(rem(a,cyclo(b)))
            count+=1
    print(count,'exact two-dimensional Fourier identities over six rings')
def main():
    checked_hypotheses()
    fourier_check()
    results=[];maxabs=F(0)
    for b,p,total in twists:
        l,u=compute(b,p);assert l>0
        r=isqrt(b*S*S)
        z0=F(2*l*r*baseScale,S*S*baseHi);z1=F(2*u*(r+1)*baseScale,S*S*baseLo)
        assert z0<=total<=z1,(b,z0,total,z1)
        maxabs=max(maxabs,z1-z0)
        results.append((b,l,u,total))
    low=min(results,key=lambda t:t[1]);high=max(results,key=lambda t:t[2])
    print(len(results),'positive accelerated sums; minimum lower endpoint',low[0],float(F(low[1],S)),'maximum upper endpoint',high[0],float(F(high[2],S)))
    print('Each 2 sqrt(b) times the sum divided by the base period encloses its integer table value; maximum enclosure width',float(maxabs))
    assert maxabs<F(1,10**8)
if __name__=='__main__':main()
