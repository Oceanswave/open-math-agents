"""Check coercivity on rows and bound the cost of increasing a single child."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys

from coupling import gradient_forms, gradient_maxima
from verify import positive_potential, primitive


def ordered_slopes(cert, order):
    """Use nonnegative successive increments in a fixed ordering of a window."""
    terms, linear = gradient_forms(cert)
    fixed = list(linear)
    pending = defaultdict(lambda: [0] * 4)
    for form, gradient in terms.items():
        normal = tuple(sum(form[j] for j in order[i:]) for i in range(4))
        if min(normal) >= 0 or max(normal) <= 0:
            sign = 1 if min(normal) >= 0 else -1
            for i in range(4):
                fixed[i] += sign * gradient[i]
        else:
            sign = 1 if next(x for x in normal if x) > 0 else -1
            normal = primitive(tuple(sign*x for x in normal))
            for i in range(4):
                pending[normal][i] += sign * gradient[i]
    return gradient_maxima({f: w for f, w in pending.items() if any(w)}, fixed)


def row_slope(cert):
    slopes = {order: ordered_slopes(cert, order) for order in permutations(range(4))}
    def total(ranks):
        result = 0
        for start in range(4):
            order = tuple(sorted(range(4), key=lambda i: ranks[start+i]))
            result += slopes[order][3-start]
        return result
    return max(map(total, permutations(range(7))))


def row_mass(cert, shift):
    """The added linear term sums to zero on every zero-padded finite row."""
    adjusted = dict(cert, ends=cert['ends']-shift, inner=cert['inner']+shift)
    lower, count = positive_potential(adjusted)
    flat = 4*(cert['ends']+cert['inner']) + 2*sum(
        w*abs(sum(f)) for *f, w, _ in cert['features'])
    if 4*lower != flat:
        raise ValueError('the constant row does not attain this lower bound')
    return flat, count


if __name__ == '__main__':
    cert = json.loads((Path(sys.argv[1])/'certificate.json').read_text())
    mass, count = row_mass(cert, int(sys.argv[2]))
    slope = row_slope(cert)
    q = Fraction(*cert['bias'])
    gain = Fraction(mass, slope)*(Fraction(*cert['rate'])-1)
    if not 0 < gain < q < 1:
        raise ValueError('the coupling constants do not give a positive threshold')
    endpoint = (q-gain)/(1-gain)
    print(f'sharp row mass coefficient {mass} on {count} rays')
    print(f'compatible seven-site slope bound {slope}')
    print(f'sufficient for p > {endpoint} (approximately {float(endpoint):.14f})')
