from fractions import Fraction
from math import gcd


def trace(word):
    a, b, c, d = 1, 0, 0, 1
    for zero in word:
        if zero:
            c, d = a+c, b+d
        else:
            a, b = a+c, b+d
    return a+d


def christoffel(k, length):
    return [((j+1)*k)//length != (j*k)//length for j in range(length)]


def check():
    a, m, b, n, x, y, z = 1, 5, 1, 6, 6, 7, 40
    words = rounds = 0
    for i in range(37):
        length = m+n
        k = a+b
        assert a*n-b*m == 1 and gcd(k, length) == 1
        if length <= 8192:
            for numerator, size, expected in [(a,m,x), (b,n,y), (k,length,z)]:
                assert trace(christoffel(numerator, size)) == expected
                words += 1
        if i == 36:
            break
        if z*z < 1 << length:
            b, n, y, z = k, length, z, x*z-y
        else:
            a, m, x, z = k, length, z, y*z-x
    assert (b,n,a,m) == (110175,568786,469291,2422747)
    assert Fraction(a,m)-Fraction(b,n) == Fraction(1,1378024575142)
    # A finite mechanical word has prefix counts floor(j*alpha+t).
    # At these lengths the enclosure endpoints give the same two allowed counts.
    midpoint = (Fraction(a,m)+Fraction(b,n))/2
    for t in [Fraction(0),Fraction(1,7),Fraction(19,31),Fraction(100,101)]:
        prefix = [(j*midpoint+t).__floor__() for j in range(1100)]
        for h in range(1,257):
            lo, hi = (Fraction(b*h,n)).__floor__(),(Fraction(a*h,m)).__ceil__()
            assert hi == lo+1
            assert all(lo <= prefix[p+h]-prefix[p] <= hi for p in range(0,800,7))
            rounds += len(range(0,800,7))
    print(f'Checked 36 Farey decisions, {words} direct matrix traces and {rounds} window counts, and reproduced the exact slope enclosure.')


if __name__ == '__main__':
    check()

