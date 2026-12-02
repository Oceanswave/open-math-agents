"""Give an exact lower bound for the period of a Lucas-Collatz cycle above a cutoff."""
from fractions import Fraction
from math import isqrt
from argparse import ArgumentParser

def first_candidate(cutoff, max_down=500000):
    """Return the first possible (ordinary period, descents, doublings)."""
    precision = 1 << 128
    mantissa_lo = mantissa_hi = precision
    exponent_lo = exponent_hi = 0
    root = isqrt(5 * precision**2)
    phi_lo = Fraction(precision + root, 2 * precision)
    phi_hi = Fraction(precision + root + 1, 2 * precision)
    offset_lo = Fraction(precision, root + 1)
    offset_hi = Fraction(precision, root)
    lo = phi_lo - (1 - offset_lo) / cutoff
    hi = phi_hi + offset_hi / cutoff
    assert 1 < lo < hi < 2
    factor_lo = (lo * precision).__floor__()
    factor_hi = (hi * precision).__ceil__()
    best = None
    for down in range(1, max_down + 1):
        mantissa_lo = mantissa_lo * factor_lo // precision
        mantissa_hi = -(-mantissa_hi * factor_hi // precision)
        if mantissa_lo >= 2 * precision:
            mantissa_lo //= 2
            exponent_lo += 1
        if mantissa_hi >= 2 * precision:
            mantissa_hi = (mantissa_hi + 1) // 2
            exponent_hi += 1
        least = exponent_lo + (mantissa_lo > precision)
        if best and down + least >= best[0]:
            return best
        if least <= exponent_hi:
            best = (down + least, down, least)
    raise ValueError("increase max_down")
if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('cutoffs', type=int, nargs='*', default=[128,1024,65536,10000000])
    for cutoff in parser.parse_args().cutoffs:
        print(cutoff, first_candidate(cutoff))
