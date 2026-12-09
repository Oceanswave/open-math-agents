"""Check smaller-slope rational covers and the two one-step height inequalities."""
from fractions import Fraction as Q
from verify_rational_secant_covers import check
from hashlib import sha256
grid=[]
for a in range(1,257):
    for b in range(a,257):
        left=2*(a+b)**2
        rhs=2*b*b+5*a*b if b>=2*a else 10*a*b
        assert left<=rhs
        grid.append(rhs-left)
print(len(grid),'independent height comparisons')
for n,m in [(0,0),(4,37),(16,4096),(64,4096),(128,8192)]:
    print('slope 4',n,m,*check(Q(4),n,m))
