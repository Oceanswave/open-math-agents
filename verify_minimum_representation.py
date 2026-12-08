"""Enumerate the four modular lattices for the equality case of MO 191889."""
from math import gcd, isqrt

FIRST = 427511122
SECOND = 1322049209
MINIMUM = FIRST**4 + SECOND**4
PRIME = 338837713
MODULUS = PRIME**2
HEIGHT = isqrt(isqrt(MINIMUM))


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def reduced_basis(root):
    u, v = (MODULUS, 0), (root, 1)
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        quotient = (2 * dot(u, v) + dot(u, u)) // (2 * dot(u, u))
        if quotient == 0:
            return u, v
        v = (v[0] - quotient * u[0], v[1] - quotient * u[1])


def positive_points(root):
    u, v = reduced_basis(root)
    assert abs(u[0] * v[1] - u[1] * v[0]) == MODULUS
    assert (u[0] - root * u[1]) % MODULUS == (v[0] - root * v[1]) % MODULUS == 0
    m_bound = HEIGHT * (abs(v[0]) + abs(v[1])) // MODULUS
    n_bound = HEIGHT * (abs(u[0]) + abs(u[1])) // MODULUS
    for m in range(-m_bound, m_bound + 1):
        for n in range(-n_bound, n_bound + 1):
            x, y = m * u[0] + n * v[0], m * u[1] + n * v[1]
            if 0 < x <= HEIGHT and 0 < y <= HEIGHT:
                yield x, y


def check():
    bases = [(17, 3), (73993169, 2), (PRIME, 2)]
    product = 1
    for prime, exponent in bases:
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        product *= prime**exponent
    assert product == MINIMUM and gcd(FIRST, SECOND) == 1
    root = FIRST * pow(SECOND, -1, MODULUS) % MODULUS
    roots = sorted({a % MODULUS for a in (root, -root, root**3, -root**3)})
    assert len(roots) == 4 and all((r**4 + 1) % MODULUS == 0 for r in roots)
    candidates = [list(positive_points(r)) for r in roots]
    found = {(x, y) for points in candidates for x, y in points if x**4 + y**4 == MINIMUM}
    assert found == {(FIRST, SECOND), (SECOND, FIRST)}
    print("Positive candidate counts", [len(points) for points in candidates])
    print("Ordered representations", sorted(found))


if __name__ == "__main__":
    check()

