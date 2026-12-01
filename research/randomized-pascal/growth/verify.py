"""Check the certificate using independent exact arithmetic in sorted-coordinate cones.

Requires NumPy. Every integer matrix product is range-checked before execution.
With --one N check a single ordering (0 through 23); the default checks all 24.
"""

from collections import defaultdict
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb, gcd
from functools import reduce
from pathlib import Path
import argparse
import json
import numpy as np

ZERO = (0, 0, 0, 0)
UNIT = [tuple(int(i == j) for i in range(4)) for j in range(4)]
MAX64 = 2**63 - 1


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


class Expression:
    """A linear form and a dictionary of absolute linear forms of four increments."""

    def __init__(self):
        self.linear = ZERO
        self.abs = defaultdict(int)

    def line(self, c, a):
        self.linear = add(self.linear, scale(c, a))

    def absolute(self, c, a):
        if not c or a == ZERO:
            return
        if min(a) >= 0:
            self.line(c, a)
            return
        if max(a) <= 0:
            self.line(-c, a)
            return
        g = reduce(gcd, a)
        sign = 1 if next(x for x in a if x) > 0 else -1
        self.abs[tuple(sign * x // g for x in a)] += g * c

    def combine(self, c, other):
        self.line(c, other.linear)
        for a, b in other.abs.items():
            self.abs[a] += c * b


def observable(cert, triple, flow=False):
    x, y, z = triple
    e = Expression()
    if flow:
        e.line(2 * cert["flux"], sub(x, z))
    else:
        e.line(2 * cert["center"], y)
        e.line(2 * cert["ends"], add(x, z))
    for a, b, c, weight, transfer in cert["features"]:
        left = add(add(scale(a, x), scale(b, y)), scale(c, z))
        right = add(add(scale(c, x), scale(b, y)), scale(a, z))
        e.absolute(transfer if flow else weight, left)
        e.absolute(-transfer if flow else weight, right)
    return e


def symbolic_controls(cert, order):
    # rank 0 is the smallest parent. Parent values are sums of nonnegative increments.
    parents = [tuple(int(j <= i) for j in range(4)) for i in order]
    u, v = cert["bias"]
    r, s = cert["rate"]
    denominator = 3 * v**3
    G = Expression()
    for sign, T in [(1, parents[:3]), (-1, parents[1:])]:
        G.combine(1, observable(cert, T))
        G.combine(2 * sign, observable(cert, T, flow=True))
    controls = [Expression() for _ in range(4)]
    for i, F in enumerate(controls):
        F.combine(-r * denominator, G)
        for bits in product([0, 1], repeat=3):
            # Sum over subsets of i positions that are forced heads.
            weight = 0
            for forced in combinations(range(3), i):
                if all(bits[j] for j in forced):
                    num = 3 * v**i // comb(3, i)
                    for j, head in enumerate(bits):
                        if j not in forced:
                            num *= u if head else v - u
                    weight += num
            if not weight:
                continue
            children = []
            for j, (a, b) in enumerate(zip(parents, parents[1:])):
                if bits[j]:
                    children.append(add(a, b))
                else:
                    children.append(
                        sub(a, b) if order[j] >= order[j + 1] else sub(b, a)
                    )
            F.combine(2 * s * weight, observable(cert, children))
    return controls


def normals_and_rays(planes):
    # A ray at an extreme point of the normalized chamber is orthogonal to
    # three independent active planes. Cofactors enumerate their null directions.
    planes = sorted(set(planes) | set(UNIT))
    m = np.asarray(planes, dtype=np.int64)
    if 6 * int(abs(m).max()) ** 3 > MAX64:
        raise OverflowError("cofactor range")
    rays = set()
    for j in range(1, len(m) - 1):
        a = m[:j, None, :]
        b = m[j]
        c = m[None, j + 1 :, :]

        def det(h, k, l):
            return (
                (a[:, :, h] * b[k] - a[:, :, k] * b[h]) * c[:, :, l]
                + (a[:, :, k] * b[l] - a[:, :, l] * b[k]) * c[:, :, h]
                + (a[:, :, l] * b[h] - a[:, :, h] * b[l]) * c[:, :, k]
            )

        cross = np.stack(
            (det(1, 2, 3), -det(0, 2, 3), det(0, 1, 3), -det(0, 1, 2)), axis=-1
        ).reshape(-1, 4)
        lo = cross.min(axis=1)
        hi = cross.max(axis=1)
        good = cross[((lo >= 0) & (hi > 0)) | ((hi <= 0) & (lo < 0))]
        if len(good):
            good = np.abs(good)
            good //= np.gcd.reduce(good, axis=1)[:, None]
            rays.update(tuple(x) for x in good.tolist())
    if not set(UNIT) <= rays:
        raise AssertionError("missing coordinate ray")
    return np.array(sorted(rays), dtype=np.int64)


def check(cert, order):
    fs = symbolic_controls(cert, order)
    normals = sorted({h for f in fs for h, w in f.abs.items() if w})
    rays = normals_and_rays(normals)
    C = np.array(normals, dtype=np.int64).T
    W = [[f.abs[h] for f in fs] for h in normals]
    L = [f.linear for f in fs]
    # Per-column absolute-sum bounds include each intermediate accumulation.
    maximum = int(rays.max())
    if maximum * max(sum(map(abs, h)) for h in normals) > MAX64:
        raise OverflowError("absolute forms")
    bound = maximum * max(
        sum(map(abs, L[i]))
        + sum(abs(ws[i]) * sum(map(abs, h)) for h, ws in zip(normals, W))
        for i in range(4)
    )
    dtype = np.int64 if bound <= MAX64 else object
    W = np.array(W, dtype=dtype)
    L = np.array(L, dtype=dtype).T
    minimum = None
    for start in range(0, len(rays), 4096):
        R = rays[start : start + 4096]
        values = R @ L + np.abs(R @ C) @ W
        current = int(values.min())
        if current < 0:
            raise ValueError(
                f"failed in ordering {order} on {R[np.unravel_index(values.argmin(), values.shape)[0]]}"
            )
        minimum = current if minimum is None else min(minimum, current)
    return len(rays), minimum


def minimum_potential_ratio(cert):
    """Minimize P on the nonnegative simplex x+y+z=1 using exact vertices."""
    planes = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    for a, b, c, weight, _ in cert["features"]:
        if weight:
            planes.update(((a, b, c), (c, b, a)))

    minimum = None
    for (a, b, c), (d, e, f) in combinations(sorted(planes), 2):
        ray = (b * f - c * e, c * d - a * f, a * e - b * d)
        if max(ray) <= 0:
            ray = tuple(-i for i in ray)
        x, y, z = ray
        if min(ray) < 0 or max(ray) == 0:
            continue
        value = 2 * cert["center"] * y + 2 * cert["ends"] * (x + z)
        for i, j, k, weight, _ in cert["features"]:
            value += weight * (abs(i*x + j*y + k*z) + abs(k*x + j*y + i*z))
        ratio = Fraction(value, x + y + z)
        minimum = ratio if minimum is None else min(minimum, ratio)
    return minimum


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--one", type=int, choices=range(24))
    args = ap.parse_args()
    cert = json.loads(args.certificate.read_text())
    if not (
        cert["rate"][0] > cert["rate"][1] > 0 and 0 < cert["bias"][0] < cert["bias"][1]
    ):
        raise ValueError("invalid rate or bias")
    seed = (
        2 * cert["center"]
        + 4 * cert["ends"]
        + sum(2 * w * (abs(a) + abs(b) + abs(c)) for a, b, c, w, _ in cert["features"])
    )
    if seed <= 0:
        raise ValueError("nonpositive seed")
    coercivity = minimum_potential_ratio(cert)
    if coercivity is None or coercivity <= 0:
        raise ValueError("potential does not give a positive lower bound")
    print("minimum potential on x+y+z=1:", coercivity, flush=True)
    count = 0
    for i, order in enumerate(permutations(range(4))):
        if args.one is not None and i != args.one:
            continue
        n, minimum = check(cert, order)
        count += 4 * n
        print("".join(map(str, order)), n, minimum, flush=True)
    print("checked", count, "integer inequalities; seed", seed)
