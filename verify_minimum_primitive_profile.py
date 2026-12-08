from fractions import Fraction
from math import gcd, prod

PROFILE = ((17, 3), (73993169, 2), (338837713, 2))
ANSWER = Fraction(1069724831946735616, 58070844716315516932247547461185511797373184983342595)
RESIDUE_COUNT = 31805349150429329388437364140077993771780340053886402314586954324212973568


def exact_depth(value, prime):
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def primitive_rate(modulus, event):
    population = hits = 0
    for x in range(modulus):
        for y in range(modulus):
            if gcd(gcd(x, y), modulus) == 1:
                population += 1
                hits += event(x, y)
    return Fraction(hits, population)


def check():
    total = 427511122**4 + 1322049209**4
    assert gcd(427511122, 1322049209) == 1
    assert all(exact_depth(total, p) == e for p, e in PROFILE)
    density = prod(Fraction(4 * (p - 1), p**e * (p + 1)) for p, e in PROFILE)
    population = prod(p**(2 * e) * (p**2 - 1) for p, e in PROFILE)
    # Each exact depth is below four. A simultaneous multiple of p in
    # both coordinates would make the depth at least four.
    assert density == Fraction(RESIDUE_COUNT, population) == ANSWER
    cases = 0
    for m, n in [(3, 4), (4, 9), (8, 15), (9, 14), (17, 12)]:
        for r, s in [(0, 1), (2, 0), (1, 2), (2, 3)]:
            def left(x, y):
                return (x**2 + 3*y) % m <= r

            def right(x, y):
                return (2*x + y**2) % n <= s

            assert primitive_rate(m*n, lambda x, y: left(x, y) and right(x, y)) == primitive_rate(m, left) * primitive_rate(n, right)
            cases += 1
    print(f'Checked {cases} primitive CRT products, all three exact valuations of the minimum, and two exact calculations of its limiting profile fraction.')


if __name__ == '__main__':
    check()

