from fractions import Fraction
from pathlib import Path
from generate_ordered_ancestor_trees import render
root=Path(__file__).resolve().parent
source,stats=render(Fraction(21,170))
assert source==(root/'CertifiedOrderedAncestorTrees.lean').read_text()
assert stats==[295,15]
assert Fraction(21,170)<Fraction(1017,8192)<Fraction(509,4096)
print('Ordered ancestor floor 21/170, 295 exact Farkas leaves, maximum bisection depth 15.')

