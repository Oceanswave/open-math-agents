"""Recalculate the reciprocal bounds with an independent Eratosthenes sieve."""
from math import isqrt

SCALE = 2**36
CUTOFF = 2**18
BASELINE = SCALE // CUTOFF
SMALL_PRIMES = (13, 37, 61)


def primes_below(limit):
    sieve = bytearray([1]) * limit
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            for multiple in range(p * p, limit, p):
                sieve[multiple] = 0
    return [p for p in range(limit) if sieve[p]]


def excess(p):
    return max(0, (SCALE + p - 1) // p - BASELINE)


def allowed(p, mask):
    for bit, q in enumerate(SMALL_PRIMES):
        if mask & (1 << bit):
            if (p + 1) % q == 0:
                return False
        elif p == q:
            return False
    return True


def main():
    primes = primes_below(CUTOFF)
    negative = [p for p in primes if p % 12 == 1]
    bounds = [sum(excess(p) for p in negative if allowed(p, mask)) for mask in range(8)]
    positive = sum(excess(p) for p in primes if p % 12 == 11)
    print("Negative excess by mask", bounds)
    print("Positive excess", positive)
    assert max(bounds) == 21_485_280_414
    assert positive == 29_050_799_676
    k = 5_421
    assert 3 * (positive + k * BASELINE) < 2 * SCALE
    for min_k, max_k in [(5, 12), (13, k)]:
        margin = SCALE - 3 * (max(bounds) + max_k * BASELINE)
        assert 3**min_k * margin > 3 * SCALE
    print("Both strict cofactor bounds hold through 5421 distinct primes.")


if __name__ == "__main__":
    main()
