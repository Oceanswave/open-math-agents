"""Enclose both extrema of the question-mark displacement on the lower Farey seed."""
from fractions import Fraction
from heapq import heappop, heappush
from pathlib import Path
import json


def decimal_prefix(value, precision):
    scaled = value.numerator * 10**precision // value.denominator
    return f"{scaled // 10**precision}.{scaled % 10**precision:0{precision}d}"


def enclose(sign, digits):
    # The seed is a single depth-five Farey edge with images 13/32 and 14/32.
    queue = []
    lower = Fraction(-1)
    sample = None
    subdivisions = 0

    def insert(a, b, c, d, index, scale):
        nonlocal lower, sample
        for numerator, denominator, ordinate in [(a, b, index), (c, d, index + 1)]:
            value = sign * (Fraction(ordinate, scale) - Fraction(numerator, denominator))
            if value > lower:
                lower = value
                sample = [numerator, denominator, ordinate, scale]
        # Monotonicity bounds the graph by the top-left and bottom-right corners.
        upper = (Fraction(index + 1, scale) - Fraction(a, b) if sign == 1
                 else Fraction(c, d) - Fraction(index, scale))
        if upper > lower:
            heappush(queue, (-upper, a, b, c, d, index, scale))

    insert(5, 12, 3, 7, 13, 32)
    while queue:
        upper = max(lower, -queue[0][0])
        if decimal_prefix(lower, digits) == decimal_prefix(upper, digits):
            return dict(digits=decimal_prefix(lower, digits), lower=str(lower), upper=str(upper),
                        witness=sample, subdivisions=subdivisions)
        _, a, b, c, d, index, scale = heappop(queue)
        insert(a, b, a + c, b + d, 2 * index, 2 * scale)
        insert(a + c, b + d, c, d, 2 * index + 1, 2 * scale)
        subdivisions += 1
    return dict(digits=decimal_prefix(lower, digits), lower=str(lower), upper=str(lower),
                witness=sample, subdivisions=subdivisions)


if __name__ == "__main__":
    found = {label: enclose(sign, 60) for sign, label in
             [(1, "maximum"), (-1, "negative_of_minimum")]}
    expected = json.loads(Path(__file__).with_name("seed-extrema.json").read_text())
    if found != expected:
        raise ValueError("The independently reconstructed enclosures differ from the recorded bounds")
    for label, result in found.items():
        print(label, result["digits"], result["subdivisions"])
