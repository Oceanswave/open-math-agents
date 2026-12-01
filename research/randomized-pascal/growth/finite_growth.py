"""Exact finite-window bounds for expected mass growth in a randomized Pascal triangle."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd


def bounds(bias, depth):
    heads, denominator = bias.as_integer_ratio()
    tails = denominator - heads

    def value(row):
        scale = gcd(*row)
        if scale == 0:
            return 0
        primitive = tuple(x // scale for x in row)
        return scale * weighted_value(min(primitive, primitive[::-1]))

    @lru_cache(maxsize=None)
    def weighted_value(row):
        if len(row) == 1:
            return row[0]
        outcomes = {(): 1}
        for a, b in zip(row, row[1:]):
            children = Counter()
            for prefix, weight in outcomes.items():
                if heads:
                    children[prefix + (a+b,)] += heads * weight
                if tails:
                    children[prefix + (abs(a-b),)] += tails * weight
            outcomes = children
        return sum(weight * value(child) for child, weight in outcomes.items())

    size = depth + 1
    divisor = denominator ** (depth * size // 2)
    flat = Fraction(value((1,) * size), divisor)
    seed = Fraction(sum(value((0,) * j + (1,) + (0,) * (depth-j))
                        for j in range(size)), divisor)
    assert flat <= seed <= size * flat
    return flat, seed


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bias', type=Fraction)
    parser.add_argument('depth', type=int)
    args = parser.parse_args()
    if not Fraction(1, 2) <= args.bias <= 1 or args.depth < 1:
        parser.error('use a bias between one half and one and a positive depth')
    flat, seed = bounds(args.bias, args.depth)
    print('constant-row lower coefficient', flat)
    print('single-seed upper coefficient', seed)
    print('growth interval (approximate)', float(flat)**(1/args.depth), float(seed)**(1/args.depth))
