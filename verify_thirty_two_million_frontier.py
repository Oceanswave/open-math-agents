from verify_checked_farey_frontier import replay
from fractions import Fraction as F
from itertools import product
from generate_fan_threshold_certificates import table,find
from generate_primitive_history_cases import integral
replay(20000000,32000000,36586457,18293230)
C=F(242,1967)
lo,hi=F(2085425337960,2443227759287),F(1811052223353,2121779660519)
box=list(map(integral,[(1,0,F(49,400)),(-1,0,-F(1,8)),(0,1,F(121,100)),(0,-1,-F(63,50))]))
for center,six,opposite in product((False,True),repeat=3):
    rows=table(C,4,opposite,six,lo,hi)
    zero=rows[5] if center else integral((-lo**2,-lo**2,C-hi))
    assert find([zero,rows[4],rows[3],*box]) is not None
print('All eight signed combinations in the three-vertex floor calculation are inconsistent by exact rational arithmetic.')
