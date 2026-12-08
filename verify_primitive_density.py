from math import gcd
from fractions import Fraction

def powerful(n):
    d=2
    while d*d<=n:
        if n%d==0:
            if n%(d*d):return False
            while n%d==0:n//=d
        d+=1
    return n==1

for h in range(1,1001):
    sum_div=sum((h//d)**2 for d in range(2,h+1))
    assert 4*sum_div<=3*h*h
for h in range(1,81):
    coprime=0
    good=0
    any_good=0
    for x in range(h+1):
        for y in range(h+1):
            hit=powerful(x**4+y**4)
            any_good+=hit
            if x and y and gcd(x,y)==1:
                coprime+=1
                good+=hit
    assert 4*coprime>=h*h
    assert Fraction(good,coprime)<=16*Fraction(any_good,(h+1)**2)
print('Checked the finite sieve bound through H=1000 and both cardinality ratios through H=80.')

