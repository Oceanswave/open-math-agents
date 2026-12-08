from fractions import Fraction
from pathlib import Path
from generate_signed_walk_trees import render
out,stats=render(Fraction(8,65))
assert stats==[315,361,17]
assert out==(Path(__file__).resolve().parent/'CertifiedSignedWalks.lean').read_text()
assert Fraction(21,170)-Fraction(8,65)==Fraction(1,2210)
print('315 exact intervals and 361 terminal witnesses checked at 8/65.')

