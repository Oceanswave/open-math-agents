"""Independently multiply the signed words, check exact rational margins, and recover the shared prefix."""
from hashlib import sha256
from pathlib import Path
from verify_rational_jumps import advance, lean_cell

root = Path(__file__).resolve().parent
old = 3_000_000
prefix = (root / 'signed-digits-3000000.txt').read_text().strip()
cell = lean_cell(root / 'GapJump3000000.lean')
for end in (3_300_000, 3_630_000, 3_993_000, 4_392_300, 4_831_530, 5_000_000):
    a, b, c, d, j, M = cell
    target = lean_cell(root / f'GapJump{end}.lean')
    assert b*d > 6*(1 << end)
    J = (a << end)//b
    scale = 1 << end
    assert J >> (end-old) == j and M == 1 << old
    assert (a*scale-J*b)*(b+d)**2 > scale*b
    assert ((J+1)*d-c*scale)*(b+d)**2 > scale*d
    tail = format(J-(j << (end-old)), f'0{end-old}b')
    assert advance(cell,tail) == target
    assert target[1]*target[2]-target[0]*target[3] == 1
    prefix += tail
    old, cell = end, target
a,b,c,d,j,M = cell
assert sha256((prefix+'\n').encode()).hexdigest() == 'cf6f308df65bc3e63c4d4f5e43a3d1dd30936b7c745ed294a536922c7b2b0a46'
assert (root/'signed-digits-5000000.txt').read_text() == prefix+'\n'
assert b*d > 6*(1 << 5_715_785)
assert b*d+715786*min(b,d)**2 > 6*(1 << 5_715_804)
assert (b+d).bit_length()-1 == 2_857_895
N = 5_715_784
A,C = (a << N)//b,(c << N)//d
assert b*A < a << N and c << N < (A+1)*d and A==C
assert (a << (N+1))//b+1 == (c << (N+1))//d
digits = format(A,f'0{N}b')
assert digits.startswith(prefix)
assert sha256(digits.encode()).hexdigest() == 'bc488d77d722311313f2fc471b1aab6673d4d02f789b9cff178aee94f4de0159'
print('Six exact Farey jumps, 5,715,784 shared digits, denominator exponent 2,857,895, and signed product bounds through 5,715,804.')

