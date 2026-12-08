"""Check the local integer update against a whole-interval Stern–Brocot evaluator."""
from fractions import Fraction
from math import gcd
from verify_simultaneous_split import image


def direct(x):
    return x if x in (0, 1) else image(x)


def local(a, b, c, d, n, i, p, q):
    u, v = c*q - d*p, b*p - a*q
    assert min(u, v) >= 0 and u+v > 0
    assert (a*u + c*v, b*u + d*v) == (p, q)
    assert gcd(u, v) == gcd(p, q) and min(b, d)*(u+v) <= q
    h = direct(Fraction(v, u+v))
    return Fraction(i*h.denominator + h.numerator, (1 << n)*h.denominator)


def cell(n, i):
    a, b, c, d = 0, 1, 1, 1
    for k in reversed(range(n)):
        if i >> k & 1:
            a, b = a+c, b+d
        else:
            c, d = a+c, b+d
    return a, b, c, d


def check():
    count = 0
    for n in range(9):
        for i in range(1 << n):
            a, b, c, d = cell(n, i)
            assert b*c - a*d == 1
            for u in range(5):
                for v in range(5):
                    if u+v:
                        p, q = a*u+c*v, b*u+d*v
                        assert local(a,b,c,d,n,i,p,q) == direct(Fraction(p,q))
                        count += 1
    observed = []
    for n,i in [(5,13),(9,215),(10,430),(14,6887),(16,27549)]:
        a,b,c,d = cell(n,i)
        z = Fraction(2*i+1, 2 << n)
        low = max(Fraction(5,12),Fraction(a,b),Fraction(i,1 << n))
        high = min(Fraction(3,7),Fraction(c,d),Fraction(i+1,1 << n))
        k = 0
        while low <= z <= high:
            assert k < 3
            w = local(a,b,c,d,n,i,z.numerator,z.denominator)
            assert w == direct(z)
            if k == 0 and low <= w <= high:
                u, v = c*z.denominator-d*z.numerator,b*z.numerator-a*z.denominator
                for j in range((b*d).bit_length()):
                    if 1 << (n+1+j) <= b*d:
                        assert j*abs(u-v) < min(u,v)
            z, k = w, k+1
        observed.append(k)
    assert observed == [2,1,1,1,1]
    print(f'{count:,} local transitions agree with global evaluation. First exits: {observed}.')


if __name__ == '__main__':
    check()

