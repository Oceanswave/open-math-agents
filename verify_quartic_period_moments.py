from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random


def local(p):
    m = p*p
    fine = Counter(pow(x, 4, m) for x in range(m))
    coarse = Counter()
    for value, count in fine.items():
        coarse[value % p] += count
    divisible = sum(n * coarse[-v % p] for v, n in coarse.items())
    repeated = sum(n * fine[-v % m] for v, n in fine.items())
    actual = divisible - repeated
    assert actual == 4*p*(p-1)**2
    return actual


def verify():
    primes = (17, 41, 73, 89, 97, 113, 137, 193)
    counts = {p: local(p) for p in primes}
    cases = 0
    for n in range(1, len(primes)+1):
        for s in combinations(primes,n):
            poly = [1]
            for p in s:
                a, b = p**4-counts[p], counts[p]
                poly = [a*i+b*j for i,j in zip(poly+[0],[0]+poly)]
            mass = prod(p**4 for p in s)
            assert sum(poly) == mass
            mean = Fraction(sum(i*c for i,c in enumerate(poly)), mass)
            variance = sum((i-mean)**2*c for i,c in enumerate(poly)) / mass
            rates = [Fraction(counts[p],p**4) for p in s]
            assert mean == sum(rates)
            assert variance == sum(d*(1-d) for d in rates)
            cases += 1
    rng = Random(191889)
    trials = 1500
    for _ in range(trials):
        x = y = 0
        M = 1
        flags = []
        for p in rng.sample(primes, 4):
            m = p*p
            a, b = rng.randrange(m), rng.randrange(m)
            value = a**4+b**4
            flags.append((p,value%p == 0 and value%m != 0))
            x += M*((a-x)*pow(M,-1,m)%m)
            y += M*((b-y)*pow(M,-1,m)%m)
            M *= m
        value = x**4 + y**4
        assert all(hit == (value%p == 0 and value%(p*p) != 0) for p,hit in flags)
    print(f'Computed local counts for {len(primes)} primes and checked {cases} exact distributions and {trials} CRT pairs.')


if __name__ == '__main__':
    verify()

