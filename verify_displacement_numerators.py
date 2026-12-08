"""Independent integer replay for dyadics in (5/12,3/7), including the exact coordinate formula."""
from fractions import Fraction
from math import gcd

def question(p, q):
    if p == 0:
        return 0, 0
    if p == q:
        return 1, 0
    assert 0 < p < q
    u, v = q-p, p
    prefix = length = 0
    while u != v:
        if u > v:
            run = (u-1)//v
            u -= run*v
            prefix <<= run
        else:
            run = (v-1)//u
            v -= run*u
            prefix = ((prefix+1) << run)-1
        length += run
    return 2*prefix+1, length+1

def birth(n, j):
    a, b, c, d = 0, 1, 1, 1
    u, v = (1<<n)-j, j
    for shift in range(n-1, 0, -1):
        if (j >> shift) & 1:
            a, b = a+c, b+d
            v -= u
        else:
            c, d = a+c, b+d
            u -= v
    assert b*c-a*d == 1
    assert u == (1<<n)*c-j*d and v == j*b-(1<<n)*a
    assert gcd(u, v) == 1
    return u, v

def stern(d):
    a, b = 0, 1
    for bit in bin(d)[2:]:
        if bit == '0':
            b += a
        else:
            a += b
    return a

def main():
    census = []
    total = inside = 0
    for n in range(1, 19):
        m = 1<<n
        for j in range((5*m//12+1)|1, (3*m+6)//7, 2):
            total += 1
            p, N = question(j, m)
            assert N > n + (2*n)//5 and p & 1
            D = abs(p-(j << (N-n)))
            S = Fraction(D, 1<<(N-n))
            u, v = birth(n, j)
            assert (S < 1) == (u > 0 and v > 0)
            for k in (1, 2, 3, 7, 11):
                assert (D << k < 1 << (N-n)) == (k*u < (k+1)*v and k*v < (k+1)*u)
            if u > 0 and v > 0:
                inside += 1
                h, e = question(abs(u-v), max(u,v))
                assert S == Fraction(h, 1<<e)
                assert abs(u-v) == stern(D)
                census.append((n,j,D))
            assert (D <= 1 << ((2*n)//5)) == ((n,j)==(6,27))
    assert census == [(6,27,1),(10,431,65529),(11,861,257),(15,13775,131029),(17,55099,58720257)]
    print(f'{total} reduced dyadics tested through exponent 18. {inside} positive coordinate pairs.')
    print(census)

if __name__ == '__main__':
    main()

