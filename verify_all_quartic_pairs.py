"""Count all residue pairs independently by a fourth-power histogram."""
from collections import Counter
from math import prod

def prime_counts(p,e):
    if e==0:return 1
    roots=(int(e==1) if p==2 else 4*int(p%8==1))
    primitive=roots*p**(e-1)*(p-1)
    return primitive+(p**(2*(e-1)) if e<4 else p**6*prime_counts(p,e-4))

def factor(m):
    p=2
    while p*p<=m:
        e=0
        while m%p==0:
            m//=p;e+=1
        if e:yield p,e
        p+=1
    if m>1:yield m,1

def direct(m):
    values=Counter(pow(a,4,m) for a in range(m))
    return sum(n*values[-s%m] for s,n in values.items())

for m in [*range(1,2049),2**16,3**10,5**7,17**4,41**3]:
    assert direct(m)==prod(prime_counts(p,e) for p,e in factor(m)),m
known=[(17,3),(73993169,2),(338837713,2)]
assert prod(prime_counts(p,e) for p,e in known)==1603168940339324679731844613730604611649
assert prod(4*p**(e-1)*(p-1) for p,e in known)==186022095127614102395563529843536822272
print('All quartic pairs verified for 2048 consecutive moduli, five larger prime powers, and both counts at the minimum.')

