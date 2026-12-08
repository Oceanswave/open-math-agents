"""Recompute the Fibonacci allowance and test the rational disproof threshold exactly."""
from math import gcd
from fractions import Fraction as Q

fib=[0,1]
while fib[-1]<65536:
    fib.append(fib[-1]+fib[-2])
def depth(q):
    return next(d for d in range(len(fib)-2) if fib[d+2]>=q)
def budget(q):
    d=depth(q)
    m=max(0,2*q.bit_length()-d)
    return m+2*(m+4).bit_length()+4
for q in range(1,65537):
    d=depth(q); t=budget(q)
    assert q*q*(t+1)*(t+2)<=1<<(d+t)
    if q>=64:assert 5*max(0,2*q.bit_length()-d)<=3*(q.bit_length()-1)+9
    assert Q(1,t+4)+Q(2,(t+1)*(t+2))<=Q(1,t+1)
seen=0; closest=None
def visit(a,b,c,d,i,n):
    global seen,closest
    if 12*c<=5*d or 7*a>=3*b or n==18:return
    p=a+c;q=b+d;k=2*i+1;N=n+1
    if 5*q<12*p and 7*p<3*q:
        t=budget(q)
        assert gcd(p,q)==1 and depth(q)<=N
        z=Q(q*abs(k*q-(1<<N)*p),1<<N)
        score=z*(t+2)
        if closest is None or score<closest[0]:closest=(score,p,q,N)
        seen+=1
    visit(a,b,p,q,2*i,N)
    visit(p,q,c,d,2*i+1,N)
visit(0,1,1,1,0,0)
assert seen>5000 and closest[0]>=1
print(f"65,536 denominator budgets, {seen:,} reduced seed vertices through row 18. Minimum scaled displacement {closest[0]} at {closest[1]}/{closest[2]} (row {closest[3]}).")

