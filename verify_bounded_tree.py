"""Check the eleven-bit lemma, seed cells and the finite obstruction at depth 2,000,005."""
from pathlib import Path
from verify_rational_jumps import ROOT, advance, lean_cell, word

def check_words():
    first = 0
    centered = 0
    for w in range(2048):
        s = format(w, "011b")
        a, c, b, d = word(s)
        if max(a+b, c+d)**2 <= 2048:
            first += 1
            continue
        for k in range(10):
            t = 1 << (11-k)
            r = w % t
            if min(word(s[:k])) > 0 and t <= 4*r and 4*(r+1) <= 3*t:
                centered += 1
                break
        else:
            raise ValueError(f"Uncovered word {s}")
    assert first+centered == 2048
    return first, centered

def main():
    counts = check_words()
    bits = (ROOT / "binary-digits.txt").read_text().strip()
    root = (0, 1, 1, 1, 0, 1)
    seed = []
    for i in range(27549*4-1, 27550*4+1):
        a,b,c,d,j,m = advance(root, format(i, "018b"))
        if a*m <= (j+1)*b and j*d <= c*m:
            seed.append(i)
    assert seed == [110198] and int(bits[:18],2) == seed[0]
    n = 18
    current = advance(root, bits[:n])
    while n < 8192:
        a,b,c,d,_,_ = current
        for end in range(min(8192, n+n//10+12), n, -1):
            target = advance(current,bits[n:end])
            _,_,_,_,j,m = target
            if j*b < m*a and m*c < (j+1)*d:
                break
        else:
            raise ValueError(f"No valid dyadic containment at depth {n}")
        current = target
        n = end
    endpoints = sorted(int(f.stem[7:]) for f in ROOT.glob("GapJump*.lean") if int(f.stem[7:]) <= 2_000_005)
    for end in endpoints[1:]:
        a,b,c,d,_,_ = current
        current = lean_cell(ROOT / f"GapJump{end}.lean")
        _,_,_,_,j,m = current
        assert j*b < m*a and m*c < (j+1)*d
    a,b,c,d,j,m = current
    assert m == 1<<2000005 and max(b,d)**2 > (1<<286567)*m
    print(f"Verified all 2,048 short words ({counts[0]} small, {counts[1]} centered), unique seed, interval nesting, and threshold 2^286567.")

if __name__=="__main__":
    main()

