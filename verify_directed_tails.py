"""Replay a directed tail at its least admissible cutoff using integer and rational arithmetic."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from verify_signed_covers import L, R, IntervalUnion, arcs
from verify_forbidden_covers import farey_image


def image(r):
    return F(*farey_image(r.numerator, r.denominator))


def make_certificate(r):
    y = image(r)
    assert L <= y <= R and r != y
    gap = abs(y - r)
    Q = isqrt((gap.denominator - 1) // gap.numerator)
    assert Q * Q * gap < 1 <= (Q + 1) ** 2 * gap
    side = y < r
    lo, hi = (L, y) if side else (y, R)
    union = IntervalUnion()
    rows = []
    def insert(r, f):
        for a, b, kind, x in arcs(r, f, Q, side):
            rows.append((a, b, kind, x))
            union.insert(a, b)
    fl, fr = image(L), image(R)
    insert(L, fl)
    insert(R, fr)
    cells = [(L, R, fl, fr)]
    while not union.contains(lo, hi):
        nxt = []
        for a, b, fa, fb in cells:
            w = F(1, (a.denominator + b.denominator) ** 2)
            left = max(lo, min(a - w, fa))
            right = min(hi, max(b + w, fb))
            if right < left or union.contains(left, right):
                continue
            m = F(a.numerator + b.numerator, a.denominator + b.denominator)
            fm = (fa + fb) / 2
            insert(m, fm)
            nxt.extend(((a, m, fa, fm), (m, b, fm, fb)))
        assert nxt or union.contains(lo, hi)
        cells = nxt
    rows.sort()
    i, reach, chain = 0, lo, []
    while reach <= hi:
        best = reach
        chosen = None
        while i < len(rows) and rows[i][0] < reach:
            if best < rows[i][1]:
                best = rows[i][1]
                chosen = rows[i][2:]
            i += 1
        assert chosen is not None
        chain.append(chosen)
        reach = best
    return Q, side, chain


def replay(r, Q, side, chain):
    y = image(r)
    assert side == (y < r)
    gap = abs(y - r)
    assert Q ** 2 * gap < 1 <= (Q + 1) ** 2 * gap
    start, stop = (L, y) if side else (y, R)
    for kind, s in chain:
        z = image(s)
        if kind == 'd':
            lo, hi = sorted((s, z))
        else:
            assert s.denominator > Q
            w = F(1, s.denominator ** 2)
            if side:
                assert kind == 'r' and s < z
                lo, hi = s - w, s
            else:
                assert kind == 'l' and z < s
                lo, hi = s, s + w
        assert lo < start < hi
        start = hi
    assert stop < start


def samples(limit):
    left, right = L, R
    for depth in range(1, limit + 1):
        r = F(left.numerator + right.numerator, left.denominator + right.denominator)
        y = image(r)
        assert y != r
        if r < y:
            right = r
        else:
            left = r
        if L <= y <= R:
            yield depth, r


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--depths', default='4,8,12,16,24,32,48,64,96,128,192,256')
    args = parser.parse_args()
    depths = set(map(int, args.depths.split(',')))
    for d, r in samples(max(depths)):
        if d in depths:
            Q, side, chain = make_certificate(r)
            replay(r, Q, side, chain)
            data = ''.join(f'{kind} {s}\n' for kind, s in chain).encode()
            print(d, r, Q, 'left' if side else 'right', len(chain),
                  sum(kind != 'd' for kind, _ in chain), sha256(data).hexdigest(), flush=True)

