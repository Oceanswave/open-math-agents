"""Certify v_9(p)^7 > (4p)^27 throughout [1/2, 1] using integer coefficients."""

from fractions import Fraction
from math import comb

from finite_growth import bounds


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def power(poly, exponent):
    result = [1]
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


def cone_coefficients():
    depth = 9
    coins = depth * (depth + 1) // 2
    # Each outcome contributes at most 2^depth, across at most 2^coins histories.
    radix = 1 << (coins + depth + 1)
    bias = Fraction(radix, radix + 1)
    value, _ = bounds(bias, depth)
    packed = value * (radix + 1) ** coins
    assert packed.denominator == 1
    encoded = int(packed)
    counts = []
    for _ in range(coins + 1):
        encoded, coefficient = divmod(encoded, radix)
        counts.append(coefficient)
    assert encoded == 0
    return counts


def certify():
    counts = cone_coefficients()
    degree = len(counts) - 1
    # With p=(1+2x)/(2+2x), (2+2x)^45 v_9(p) is the following polynomial.
    flat = [2**k * sum(counts[j] * comb(j, k) for j in range(k, degree + 1))
            for k in range(degree + 1)]
    left = power(flat, 7)
    right = multiply(power([4, 8], 27), power([2, 2], 7 * degree - 27))
    assert len(left) == len(right) == 316
    surplus = [a - b for a, b in zip(left, right)]
    assert min(surplus) > 0
    assert counts[-1] == 512 and 512**7 > 4**27
    return len(surplus), min(surplus)


if __name__ == '__main__':
    count, smallest = certify()
    print('strictly positive coefficients:', count)
    print('smallest coefficient:', smallest)
