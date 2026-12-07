"""Replay the finite fan inequalities with integer arithmetic and an independent cell traversal."""
from fractions import Fraction


def children(s):
    b, d, l, h = s
    gap = 2 * (l - h) + d - b
    return (b, b + d, 2 * l, -gap), (b + d, d, gap, 2 * h)


def alive(s, depth):
    b, d, l, h = s
    if l > b or h > d:
        return False
    return depth == 0 or any(alive(child, depth - 1) for child in children(s))


def indices(t):
    return {i for i in (0, 1, t-3, t-2, t-1, t) if 0 <= i <= t}


def probes(e, q, m, g):
    t = m // g
    all_i = range(t + 1)
    short = indices(t)
    amber = {i for i in all_i if 2 * (1 << i) * (m - i*g) >= e + i*q}
    red = {i for i in all_i if i > 0 and (1 << i) * (m - i*g) >= e + i*q}
    assert bool(red) == bool(red & short)
    assert bool(amber) == bool(amber & short)
    for i in amber:
        if i >= 2 and i + 8 <= t:
            assert i + 3 in red
    if not red:
        positions = {i for i in all_i if i <= 1 or t < i + 8}
        assert len(positions) <= 10 and amber <= positions
    return bool(red), bool(amber)


def main():
    total = 0
    for m in range(61):
        for g in range(1, 10):
            for e in [1, 3, 9, 35, 61]:
                for q in [2, 11, 42, 105, 499]:
                    probes(e, q, m, g)
                    total += 1
    classified = [0, 0, 0]
    mirrors = set()
    for b in range(3, 27):
        for d in range(3, 27):
            for l in range(1, (b+1)//2):
                for h in range(1, (d+1)//2):
                    u, v = d-2*h, b-2*l
                    gap = u-v
                    if not gap:
                        continue
                    m, g, q = min(u, v), abs(gap), b+d
                    e = b if gap > 0 else d
                    t = m//g
                    left, right = children((b, d, l, h))
                    sibling = left if gap > 0 else right
                    assert q*m + e*g == 2*(b*d - b*h - d*l)
                    red, amber = probes(e, q, m, g)
                    if red:
                        assert alive(sibling, 11)
                        mirrors.add(gap > 0)
                        classified[0] += 1
                    elif not amber:
                        assert not alive(sibling, t+1)
                        classified[1] += 1
                    else:
                        classified[2] += 1
    assert all(classified) and len(mirrors) == 2
    j = 27549
    # Recover the Farey endpoints independently from the binary word for the cell.
    a, b, c, d = 0, 1, 1, 1
    for bit in f'{j:016b}':
        if bit == '0':
            c, d = a+c, b+d
        else:
            a, b = a+c, b+d
    s = (1237, 697, 607, 302)
    for n in range(16, 528):
        M = 1 << n
        l, h = M*a-j*b, (j+1)*d-M*c
        assert s == (b, d, l, h)
        u, v, q = d-2*h, b-2*l, b+d
        G = u-v
        assert G != 0
        e, m, g = b if G > 0 else d, min(u, v), abs(G)
        err = abs(Fraction(a+c,q)-Fraction(2*j+1,2*M))
        assert 2*M*q*err == g and q*m+e*g == 2*M
        for i in (0, 1, 2, 4, 13, 29):
            for k in (0, 1):
                D = e+i*q
                hit = D <= (1 << (i+k))*(m-i*g)
                bound = Fraction(1,q*D)-Fraction(1,2*M*(1 << (i+k)))
                assert hit == (err <= bound)
        lc, rc = children(s)
        if G <= 0:
            c, d, j, s = a+c, b+d, 2*j, lc
        else:
            a, b, j, s = a+c, b+d, 2*j+1, rc
    print(f'{total} parameter sets; {classified[0]} witness, {classified[1]} extinct, '
          f'{classified[2]} intermediate signed cells; 512 canonical rational envelopes verified.')


if __name__ == '__main__':
    main()


