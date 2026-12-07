"""Repeat the rational separation subdivision using Python integers."""
from pathlib import Path
import re

BITS = 8192
Q = 1 << BITS
WINDOW = int(re.search(r"def first8192 : ℕ := (0x[0-9a-f]+)", Path(__file__).with_name("SeparationWindows8192.lean").read_text())[1], 16)
TERMINAL = tuple(int(h, 16) for h in re.search(r"def terminal : Box := ⟨([^⟩]+)⟩", Path(__file__).with_name("CapturedRationals8192.lean").read_text())[1].split(","))
EXCEPTIONS = {(1, 2), (3, 7), (8, 19), (4, 7), (11, 19)}


def check(mode):
    local = mode in ("local", "local-window")
    confined = mode in ("windows", "local-window")
    factor = 1 if local else 2
    work = [(0, 1, 1, 1, 0, 1)]
    exceptions = set()
    windows = set()
    visited = 0
    while work:
        a, b, c, d, j, m = work.pop()
        visited += 1
        p, q = a + c, b + d
        if not confined and q > Q:
            continue
        if local and (65536*c <= 27549*d or 65536*a >= 27550*b):
            continue
        if mode == "local-window" and (a,b,c,d,j,m) == TERMINAL:
            windows.add(j)
            continue
        if mode == "windows" and m == Q and (WINDOW <= j < WINDOW+2 or Q-WINDOW-2 <= j < Q-WINDOW):
            windows.add(j)
            continue
        if factor*q*q*(j*d-m*c) > m*d or factor*q*q*(m*a-(j+1)*b) > m*b:
            continue
        if not local and ((j*b == a*m and m >= 2*b*q) or ((j+1)*d == c*m and m >= 2*d*q)):
            continue
        assert not confined or m < Q, "subdivision reached an uncovered window"
        v, w = 2*j+1, 2*m
        in_region = not local or 27549*q < 65536*p < 27550*q
        if in_region and factor*q*abs(v*q-p*w) <= w:
            exceptions.add((p, q))
        work.append((p, q, c, d, v, w))
        work.append((a, b, p, q, v-1, w))
    assert exceptions == (set() if local else EXCEPTIONS)
    if local and confined:
        assert windows == {WINDOW}
    elif confined:
        assert windows and all((Q-1-j) in windows for j in windows)
    print(mode, "visited", visited, "exceptions", sorted(exceptions), "terminal window cells", len(windows), flush=True)


if __name__ == "__main__":
    for case in ("global", "local", "windows", "local-window"):
        check(case)

