"""Verify a four-site Pascal growth certificate using integer arithmetic.

Run python3 verify.py DIRECTORY, where DIRECTORY contains certificate.json
and cones.json.gz. No third-party packages or optimization solver are needed.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import combinations, permutations, product
import json
from math import comb, gcd, lcm
from pathlib import Path

SLOPE_DENOMINATOR = 2**20
UNIT = tuple(tuple(int(j == i) for j in range(5)) for i in range(5))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def primitive(x):
    divisor = gcd(*x)
    return tuple(a // divisor for a in x)


class Expression:
    """A linear term plus a signed sum of absolute linear forms."""

    def __init__(self):
        self.linear = [0] * 5
        self.absolute = defaultdict(int)

    def add_linear(self, weight, form):
        for i, value in enumerate(form):
            self.linear[i] += weight * value

    def add_absolute(self, weight, form):
        if weight == 0 or not any(form):
            return
        if min(form) >= 0:
            self.add_linear(weight, form)
        elif max(form) <= 0:
            self.add_linear(-weight, form)
        else:
            divisor = gcd(*form)
            first = next(x for x in form if x)
            normal = tuple(x // (divisor if first > 0 else -divisor) for x in form)
            self.absolute[normal] += weight * divisor


def add_observable(expr, cert, entries, multiplier, flux):
    columns = tuple(zip(*entries, strict=True))
    if flux:
        e, b = cert["end_flux"], cert["inner_flux"]
        linear = (2*e, 2*b, -2*b, -2*e)
    else:
        e, b = cert["ends"], cert["inner"]
        linear = (2*e, 2*b, 2*b, 2*e)
    expr.add_linear(multiplier, [dot(linear, col) for col in columns])
    for *coefficients, weight, transfer in cert["features"]:
        left, right = (transfer, -transfer) if flux else (weight, weight)
        expr.add_absolute(multiplier * left, tuple(dot(coefficients, c) for c in columns))
        expr.add_absolute(multiplier * right, tuple(dot(coefficients[::-1], c) for c in columns))


def local_surplus(cert, order, forced):
    """Expand the cleared transition inequality in five nonnegative increments."""
    u, v = cert["bias"]
    hu, hv = cert.get("upper", [1, 1])
    common = lcm(v, hv)
    u, hu, v = u*(common//v), hu*(common//hv), common
    r, s = cert["rate"]
    denominator = 12 * v**4
    parents = [tuple(int(t <= rank) for t in range(5)) for rank in order]
    result = Expression()
    for j in (0, 1):
        add_observable(result, cert, parents[j:j+4], -r*denominator, False)
        add_observable(result, cert, parents[j:j+4], (4*j-2)*r*denominator, True)
    for heads in product((False, True), repeat=4):
        count = sum(heads)
        mass = 0
        for upper_heads in range(max(0, forced+count-4), min(count, forced)+1):
            upper_tails = forced-upper_heads
            lower_heads = count-upper_heads
            lower_tails = 4-forced-lower_heads
            arrangements = comb(count, upper_heads)*comb(4-count, upper_tails)
            mass += arrangements*hu**upper_heads*(v-hu)**upper_tails*u**lower_heads*(v-u)**lower_tails
        mass *= 12 // comb(4, forced)
        children = []
        for j, head in enumerate(heads):
            pair = zip(parents[j], parents[j+1], strict=True)
            children.append(tuple(a+b if head else abs(a-b) for a, b in pair))
        add_observable(result, cert, children, 2*s*mass, False)
    return result


def check_tree(expr, tree):
    terms = sorted((f, w) for f, w in expr.absolute.items() if w)

    @lru_cache(maxsize=None)
    def evaluate(ray):
        return dot(expr.linear, ray), tuple(dot(form, ray) for form, _ in terms)

    def check(rays, node):
        if len(node) == 6:
            i, j, a, b, left, right = node
            if not (0 <= i < 5 and 0 <= j < 5 and i != j and a > 0 and b > 0):
                raise ValueError("invalid simplicial split")
            new_ray = primitive(tuple(a*x + b*y for x, y in zip(rays[i], rays[j], strict=True)))
            first, second = list(rays), list(rays)
            first[i], second[j] = new_ray, new_ray
            return check(first, left) + check(second, right)
        if len(node) != 2:
            raise ValueError("invalid leaf")
        codes, extras = node
        if codes < 0:
            raise ValueError("negative packed slope code")
        extra = iter(extras)
        values = [evaluate(r) for r in rays]
        lower = [SLOPE_DENOMINATOR * value for value, _ in values]
        for t, (_, w) in enumerate(terms):
            at = [values[i][1][t] for i in range(5)]
            if w < 0 or min(at) >= 0 or max(at) <= 0:
                # Negative weights use the triangle inequality. A form of
                # fixed sign on the whole cone is already exactly linear.
                line = [SLOPE_DENOMINATOR*w*abs(x) for x in at]
            else:
                tag, codes = codes % 4, codes // 4
                slope = (-SLOPE_DENOMINATOR, 0, SLOPE_DENOMINATOR)[tag] if tag < 3 else next(extra)
                if abs(slope) > SLOPE_DENOMINATOR:
                    raise ValueError("unsupported lower slope")
                line = [w*slope*x for x in at]
            lower = [x+y for x, y in zip(lower, line, strict=True)]
        if codes or next(extra, None) is not None or min(lower) < 0:
            raise ValueError("failed integer leaf bound or unused slope")
        return 1

    return check(UNIT, tree)


def positive_potential(cert):
    """Minimize P on the simplex of nonnegative four-site windows with sum one."""
    normals = {tuple(int(i == j) for i in range(4)) for j in range(4)}
    for *f, weight, _ in cert["features"]:
        if weight:
            normals.update((tuple(f), tuple(reversed(f))))

    def determinant(a, b, c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))

    rays = set()
    for triple in combinations(sorted(normals), 3):
        ray = tuple((-1)**i * determinant(*(v[:i] + v[i+1:] for v in triple)) for i in range(4))
        if max(ray) <= 0:
            ray = tuple(-x for x in ray)
        if min(ray) >= 0 and max(ray) > 0:
            rays.add(primitive(ray))

    def energy(ray):
        a, b, c, d = ray
        value = 2*cert["ends"]*(a+d) + 2*cert["inner"]*(b+c)
        for *f, w, _ in cert["features"]:
            value += w*(abs(dot(f, ray)) + abs(dot(f, ray[::-1])))
        return value

    return min(Fraction(energy(ray), sum(ray)) for ray in rays), len(rays)


def verify(directory):
    cert = json.loads((directory / "certificate.json").read_text())
    u, v = cert["bias"]
    r, s = cert["rate"]
    if not (0 < Fraction(u, v) < Fraction(*cert.get("upper", [1, 1])) <= 1 and 0 < s < r):
        raise ValueError("invalid probability or growth rate")
    orders = list(permutations(range(5)))
    # Reversal preserves P and negates H, exchanging left and right parents.
    required = {(i, k) for i, order in enumerate(orders) if order < order[::-1] for k in range(5)}
    leaves = 0
    with gzip.open(directory / "cones.json.gz", "rt") as stream:
        for i, k, tree in json.load(stream):
            if (i, k) not in required:
                raise ValueError("duplicate or unexpected control")
            leaves += check_tree(local_surplus(cert, orders[i], k), tree)
            required.remove((i, k))
    if required:
        raise ValueError("missing controls")
    lower, rays = positive_potential(cert)
    seed = 4*(cert["ends"]+cert["inner"])
    upper = 4*(abs(cert["ends"])+abs(cert["inner"]))
    for *f, w, _ in cert["features"]:
        seed += 2*w*sum(map(abs, f))
        upper += 2*abs(w)*sum(map(abs, f))
    if min(lower, seed, upper) <= 0:
        raise ValueError("positivity check failed")
    print(f"300 controls checked up to reversal, {leaves} certified leaves")
    print(f"minimum normalized potential {lower} on {rays} rays")
    print(f"row seed {seed}, row upper coefficient {upper}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    verify(parser.parse_args().directory)
