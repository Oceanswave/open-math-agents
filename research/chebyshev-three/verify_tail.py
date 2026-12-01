"""Recompute the finite integer bounds in the Chebyshev wheel-sieve certificate."""
from itertools import accumulate
from math import factorial, gcd
from operator import mul

SCALE = 2**36
BASELINE = 2**18
POSITIVE_EXCESS = 29_050_799_676
NEGATIVE_EXCESS = 21_485_280_414
PRIMES = [5, 7, 11, 13, 17, 19, 23]


def count_below(cutoff):
    wheels = list(accumulate(PRIMES, mul))
    totients = list(accumulate((p - 1 for p in PRIMES), mul))
    return min(
        (cutoff // (12 * wheel) + 1) * totient + 32
        for wheel, totient in zip(wheels[2:], totients[2:])
    )


def main():
    for p in PRIMES:
        assert p > 1 and all(p % d for d in range(2, p))
    assert all(gcd(w, 12) == 1 and factorial(31) % w == 0 for w in accumulate(PRIMES, mul))
    weight = BASELINE
    extra_cost = 0
    for _ in range(625):
        next_weight = max(1, weight - max(1, weight // 64))
        cutoff = SCALE // next_weight + 1
        assert next_weight * cutoff >= SCALE
        extra_cost += (weight - next_weight) * count_below(cutoff)
        weight = next_weight
    assert (weight, extra_cost) == (3, 36_264_256_832)
    positive = POSITIVE_EXCESS + extra_cost
    negative = NEGATIVE_EXCESS + extra_cost
    assert 11 * (positive - negative) > SCALE
    last_forced = (SCALE - positive) // weight
    first_opposite = (72 * SCALE - positive) // weight + 1
    assert last_forced == 1_134_806_742
    assert first_opposite == 1_627_495_756_162
    print(f'Positive constant {positive:,}. Negative constant {negative:,}.')
    print(f'One residue through {last_forced:,} factors.')
    print(f'Residue 73 requires at least {first_opposite:,} factors.')


if __name__ == '__main__':
    main()
