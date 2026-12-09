"""Enclose 2 P(pi/4) using only integers and replay finite Hecke identities."""
from fractions import Fraction as Q
from math import isqrt
from decimal import Decimal, localcontext

def arctan(x, terms):
    s = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(terms))
    v = s + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(s,v), max(s,v)

def floor(x):
    return x.numerator // x.denominator

def ceil(x):
    return -floor(-x)

def exp_minus(x, terms):
    term = Q(1)
    s = term
    for k in range(1, terms+1):
        term *= -x/k
        s += term
    u = s-term*x/(terms+1)
    return min(s,u), max(s,u)

S = 10**80
alo, ahi = arctan(Q(1,5), 68)
blo, bhi = arctan(Q(1,239), 24)
# pi/4 = 4 atan(1/5) - atan(1/239)
c0, c1 = Q(floor(S*(4*alo-bhi)), S), Q(ceil(S*(4*ahi-blo)), S)
assert 0 < c0 < c1 < 1
lo = floor(S * exp_minus(c1,85)[0])
hi = ceil(S * exp_minus(c0,85)[1])
assert 0 < lo <= hi < S//2

primes = [3,5,7,11,13,17,19]
N = 250
limit = 21*max(primes)**2
a = [0]*(limit+1)
for x in range(-isqrt(limit),isqrt(limit)+1):
    if x%4 != 1:
        continue
    h = isqrt(limit-x*x)
    for y in range(-h,h+1):
        if y%2 == 0:
            a[x*x+y*y] += x

# Horner enclosures with outward rounding for either sign of every term.
L = U = 0
for n in range(N, -1, -1):
    products = [L*lo,L*hi,U*lo,U*hi]
    coefficient = Q(2*a[n]*S,n) if n else Q(0)
    L = floor(Q(min(products),S)+coefficient)
    U = ceil(Q(max(products),S)+coefficient)
# |a_n| <= (2 sqrt(n)+1)^2 sqrt(n) <= 9 n^2 for n >= 1.
tail = ceil(Q(18*(N+2)*S, 2**N))
L -= tail
U += tail
prefix = 92703733865068595921692517359763002310879941176088345279296402252801
digits = len(str(prefix))
with localcontext() as ctx:
    ctx.prec = 88
    print('positive base radial period in', Decimal(L)/S, Decimal(U)/S)
assert U-L < 10**10
assert L*10**digits >= prefix*S and U*10**digits < (prefix+1)*S

checks = 0
for p in primes:
    for n in range(limit//p+1):
        assert a[p*n] == a[p]*a[n]-(p*a[n//p] if n%p == 0 else 0)
        checks += 1
    for b in range(1, 19):
        for r in range(b):
            # Indicator functions for each residue span all b-periodic weights.
            weight = lambda n: int(n % b == r)
            for length in (3,11,21):
                A = sum(Q(a[n]*weight(n//p),n) for n in range(p,p*p*length,p))
                B = sum(Q(a[n]*weight(p*n),n) for n in range(1,length))
                C = sum(Q(a[n]*weight(n),n) for n in range(1,p*length))
                assert p*A+B == a[p]*C
                checks += 1
print(checks, 'exact Hecke recurrence and distribution checks')
