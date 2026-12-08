"""Recheck all deleted dyadic cells by the two integer determinant tests in FareySupportingChord.lean."""
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path
import json
from adaptive_tangent_hull import rows
from check_contact_repetitions import prune, best
from explore_tangent_hull import upper


@lru_cache(maxsize=65536)
def weights(n, j):
    if j == 1 << n:
        return 0, 1
    if not n:
        return 1, 0
    left = weights(n-1, j//2)
    if j % 2 == 0:
        return left
    right = weights(n-1, j//2+1)
    return left[0]+right[0], left[1]+right[1]


def check(n, l, j, k):
    a, b = weights(n, l)
    c, d = weights(n, j)
    e, f = weights(n, k)
    left, right = (j+1-l)*(a*f-b*e), (k-l)*(a*d-b*c)
    assert l < j < k <= 1 << n and a*d-b*c > 0 and c*f-d*e > 0
    assert left*c < right*e and left*d <= right*f


def validate():
    previous, brute, deletions = {0}, {0}, 0
    for n, hull, cells in rows(145):
        vertices = [j for j, _ in hull]
        children = {2*i+s for i in previous for s in (0,1)}
        assert set(cells) <= children
        for j in children.difference(cells):
            h = bisect_right(vertices,j)-1
            check(n, vertices[h], j, vertices[h+1])
            deletions += 1
        previous = set(cells)
        if n <= 16:
            _, survivors, _ = upper(n)
            brute = {j for j in survivors if j//2 in brute}
            assert previous == brute
    words = prune(cells, n, 7)
    assert len(words) == 146 and max(words)-min(words) == 1 << (n-1)
    blocks = [format(j, f"0{n}b") for j in words]
    for k in range(1,n+1):
        assert len({w[i:i+k] for w in blocks for i in range(n-k+1)}) == k+1
    minimum = n
    for j, w in zip(words,blocks):
        surplus, a, b, t = best(j, n)
        assert 0 <= a < b and b+t <= n and t >= b+16
        assert w[a:a+t] == w[b:b+t]
        minimum = min(minimum, surplus)
    assert minimum == 16
    motifs = json.loads(Path(__file__).with_name("critical-run-chords.json").read_text())
    assert len(motifs) == 22
    for cert in motifs.values():
        w, n = cert['word'], cert['N']
        start = int(w,2) << (n-len(w))
        j = start
        for seg in cert['segments']:
            assert j == seg['start']
            for _ in range(seg['size']):
                check(n,seg['l'],j,seg['k'])
                j += 1
        assert j == start+(1 << (n-len(w)))
    print(f"{deletions:,} exact cell exclusions, 146 length-145 words, k+1 factors through length 145, minimum repeat excess 16, 22 certified run motifs.")


if __name__ == '__main__':
    validate()

