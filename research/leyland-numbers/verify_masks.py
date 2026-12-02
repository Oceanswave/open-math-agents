"""Independently verify the square exclusions using periodic bit masks."""
from functools import lru_cache
from math import isqrt
import argparse


def run(limit):
    primes = [p for p in range(3, 510, 2)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    squares = {p: {v*v % p for v in range(p)} for p in primes}
    small = [p for p in primes if p <= 37]
    maximum = 2*limit

    @lru_cache(maxsize=None)
    def mask(p, y, parity):
        # A positive exponent equal to 0 modulo p-1 is evaluated at p-1.
        period = p*(p-1)//2
        ex = y % (p-1) or p-1
        yp = y % p
        row = 0
        for j in range(period):
            x = 2*j + parity
            n = (pow(x, ex, p) + pow(yp, x % (p-1) or p-1, p)) % p
            if n in squares[p]:
                row |= 1 << j
        width = period
        while width < maximum:
            row |= row << width
            width *= 2
        return row & ((1 << maximum)-1)

    def check(y, first, parity):
        start = (first - parity)//2
        end = 2*y
        bits = ((1 << end)-1) ^ ((1 << start)-1)
        for p in small:
            bits &= mask(p, y % (p*(p-1)), parity)
            if not bits:
                break
        exceptions = 0
        while bits:
            bit = bits & -bits
            j = bit.bit_length()-1
            bits ^= bit
            x = 2*j+parity
            for p in primes[len(small):]:
                if (pow(x,y,p)+pow(y,x,p)) % p not in squares[p]:
                    break
            else:
                if (x,y) != (6,2) or x**y+y**x != 10**2:
                    raise AssertionError((x,y))
                exceptions += 1
        return end-start, exceptions

    for label, rows in (
        ('odd fixed, even variable', ((y,2,0) for y in range(3,limit+1,2))),
        ('two even, smaller fixed', ((y,y,0) for y in range(2,limit+1,2))),
        ('even square fixed, odd variable', ((r*r,3,1) for r in range(2,isqrt(limit)+1,2))),
    ):
        count = exceptions = 0
        for y, first, parity in rows:
            n, exc = check(y, first, parity)
            count += n
            exceptions += exc
        assert exceptions == int(label == 'two even, smaller fixed')
        print(f'{label}: {count} checked, {count-exceptions} modular obstructions', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    opts = parser.parse_args()
    if not 3 <= opts.limit <= 1000000:
        parser.error('limit must be between 3 and 1000000')
    run(opts.limit)
