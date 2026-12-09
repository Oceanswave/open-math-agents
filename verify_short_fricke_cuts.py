"""Certify positive ordinary twist limits using short polynomials and Euler factors."""
from fractions import Fraction as F
from math import isqrt
from hashlib import sha256
from pathlib import Path
import json,re
from verify_cusp_periods import c0,c1,exp_minus
from verify_even_twist_symbols import ch
root=Path(__file__).resolve().parent
table=json.loads((root/'even-twist-symbols.json').read_text())['twists']
pairs=[(int(b),int(h)) for b,h in re.findall(r'\((\d+),(\d+)\)',(root/'FiniteFrickeTwists.lean').read_text().split('private theorem witness_keys')[0])]
assert [b for b,_ in pairs]==[b for b,_,_ in table]
assert all((h*h+1)%b==0 for b,h in pairs)
S=1<<55
limit=16*max(b for b,_,_ in table)
spf=list(range(limit+1))
for p in range(2,isqrt(limit)+1):
    if spf[p]==p:
        for n in range(p*p,limit+1,p):
            if spf[n]==n:spf[n]=p
a=[0]*(limit+1)
a[1]=1
for n in range(3,limit+1,2):
    p=spf[n]
    if n==p:
        if p%4==1:
            x=next(x for x in range(1,isqrt(p)+1,2) if isqrt(p-x*x)**2==p-x*x)
            a[p]=2*(x if x%4==1 else -x)
    else:
        m=n//p
        a[n]=a[p]*a[m]-(p*a[m//p] if m%p==0 else 0)
assert all(abs(c)<=n for n,c in enumerate(a))
def ceil(x):return -((-x.numerator)//x.denominator)
def bound(b,p):
    N=16*b
    # The scale is pi/(4b). Twelve terms and thirteen terms enclose its exponential.
    lo=int(S*exp_minus(c1/b,12)[0]);hi=ceil(S*exp_minus(c0/b,12)[1])
    chi=[ch(n,p)*(ch(n,b//p) if b!=p else 1) for n in range(b)]
    # Work backward with interval Horner evaluation, scaling by S.
    low=0;high=0
    for n in reversed(range(1,N)):
        k=2*a[n]*chi[n%b]*S
        low=(low*(lo if low>=0 else hi))//S + k//n
        high=-((-high*(hi if high>=0 else lo))//S) - ((-k)//n)
    low=low*(lo if low>=0 else hi)//S
    high=-((-high*(hi if high>=0 else lo))//S)
    # Exponentiate the upper bound with outward integer rounding.
    power=S;base=hi;k=N
    while k:
        if k%2:power=-((-power*base)//S)
        base=-((-base*base)//S);k//=2
    tail=-((-2*power*S)//(S-hi))
    return low-tail,high+tail,tail
rows=[]
for b,p,_ in table:
    low,high,tail=bound(b,p)
    assert 0<low<=high
    rows.append((b,low,high,tail))
small=min(rows,key=lambda t:t[1]);largest=max(t for _,_,_,t in rows)
print(len(rows),'positive lower bounds at cutoff 16b; minimum',small[0],float(F(small[1],S)))
print('largest absolute tail bound',float(F(largest,S)))
print('scaled integer result digest',sha256(''.join(' '.join(map(str,r))+'\n' for r in rows).encode()).hexdigest())
