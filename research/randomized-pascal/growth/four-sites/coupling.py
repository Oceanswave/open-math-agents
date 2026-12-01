"""Compute one-sided slopes and the corresponding bias bound for a verified potential."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

from verify import dot, positive_potential, primitive


def determinant(rows):
    if not rows:
        return 1
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        a, b = rows
        return a[0]*b[1] - a[1]*b[0]
    a, b, c = rows
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


@lru_cache(maxsize=8192)
def extreme_rays(dimension, normals, nonnegative):
    """Extreme rays of all chambers whose indicated coordinates are nonnegative."""
    axes = {tuple(int(i == j) for i in range(dimension)) for j in range(dimension)}
    planes = axes.union(normals)
    rays = set()
    for active in combinations(sorted(planes), dimension - 1):
        ray = tuple((-1)**i * determinant([row[:i] + row[i+1:] for row in active])
                    for i in range(dimension))
        if any(ray):
            ray = primitive(ray)
            for direction in (ray, tuple(-x for x in ray)):
                if all(direction[i] >= 0 for i in nonnegative):
                    rays.add(direction)
    return sorted(rays)


def gradient_forms(cert):
    """Write each gradient as its linear part and the contributions of signed forms."""
    weights = defaultdict(int)
    for *form, weight, _ in cert["features"]:
        for normal in (tuple(form), tuple(reversed(form))):
            if next(x for x in normal if x) < 0:
                normal = tuple(-x for x in normal)
            weights[normal] += weight
    terms = {form: tuple(w*x for x in form) for form, w in weights.items() if w}
    linear = (2*cert["ends"], 2*cert["inner"], 2*cert["inner"], 2*cert["ends"])

    return terms, linear


def coordinate_slopes(cert):
    """Maximize each coordinate of the gradient on full-dimensional positive chambers."""
    return gradient_maxima(*gradient_forms(cert))


def gradient_maxima(terms, linear):
    """Maximize each gradient component over signs realized on the positive orthant."""
    # A positive point away from every plane gives an attained initial gradient.
    t = 2
    while any(dot(f, (1, t, t*t, t**3)) == 0 for f in terms):
        t += 1
    point = (1, t, t*t, t**3)
    best = [linear[i] + sum((1 if dot(f, point) > 0 else -1)*w[i] for f, w in terms.items())
            for i in range(4)]

    def visit(dimension, forms, fixed, nonnegative):
        if not forms:
            for i in range(4):
                best[i] = max(best[i], fixed[i])
            return
        if all(fixed[i] + sum(abs(w[i]) for w in forms.values()) <= best[i] for i in range(4)):
            return
        for ray in extreme_rays(dimension, tuple(sorted(forms)), nonnegative):
            gradient = list(fixed)
            pending = defaultdict(lambda: [0]*4)
            pivot = next(i for i, x in enumerate(ray) if x)
            for normal, weights in forms.items():
                value = dot(normal, ray)
                if value:
                    sign = 1 if value > 0 else -1
                    for i in range(4):
                        gradient[i] += sign*weights[i]
                else:
                    # Subtract a multiple of the ray from the perturbation to
                    # set the pivot coordinate to zero without changing this sign.
                    reduced = primitive(normal[:pivot] + normal[pivot+1:])
                    sign = 1 if next(x for x in reduced if x) > 0 else -1
                    if sign < 0:
                        reduced = tuple(-x for x in reduced)
                    for i in range(4):
                        pending[reduced][i] += sign*weights[i]
            restricted = tuple(i - int(i > pivot) for i in nonnegative if ray[i] == 0)
            visit(dimension - 1, {f: w for f, w in pending.items() if any(w)}, gradient, restricted)

    visit(4, terms, linear, tuple(range(4)))
    return best


def coupling_bound(cert):
    slopes = coordinate_slopes(cert)
    minimum, _ = positive_potential(cert)
    mass = 4*minimum
    total_slope = sum(slopes)
    rate = Fraction(*cert["rate"])
    bias = Fraction(*cert["bias"])
    if not (0 < mass and 0 < bias < 1 and 1 < rate < 2 and min(slopes) >= 0):
        raise ValueError("the certificate is outside the stated coupling hypotheses")
    k = mass*(rate-1)/total_slope
    if not 0 < k < bias:
        raise ValueError("the stated endpoint formula requires 0 < k < bias")
    return slopes, mass, (bias-k)/(1-k)


if __name__ == "__main__":
    certificate = json.loads((Path(sys.argv[1]) / "certificate.json").read_text())
    slopes, mass, threshold = coupling_bound(certificate)
    print("coordinate slopes:", *slopes)
    print("row mass coefficient:", mass)
    print("sufficient for p >", threshold, "(approximately", float(threshold), ")")
