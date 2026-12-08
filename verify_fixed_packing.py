"""Check the rational constants used in the fixed-set packing inequality."""
from fractions import Fraction as F

row = [(0, 1), (1, 1)]
for _ in range(7):
    finer = [row[0]]
    for (a, b), (c, d) in zip(row, row[1:]):
        finer.extend(((a+c, b+d), (c, d)))
    row = finer
assert row[9] == (4, 19) and row[119] == (15, 19)
spatial = F(4, 19)
ordinate = F(9, 128)
local = (spatial - ordinate) / (2 * (1-spatial))
gap = local / 4
shrink = 1-gap
assert local == F(341, 3840) and gap == F(341, 15360)
assert 2**32 * (shrink / 2)**31 < 1
assert shrink**31 < F(63, 64)**32
print('Porosity', gap, 'total child length ratio', shrink, 'packing exponent', F(31, 32))

