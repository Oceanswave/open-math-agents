"""Independently verify the Farey geometry at 01 cells and enumerate the run-pair inequality."""
from fractions import Fraction
from itertools import pairwise
points=[(0,1),(1,1)]
checked=0
for n in range(1,15):
    points=[u for ((a,b),(c,d)) in pairwise(points) for u in ((a,b),(a+c,b+d))]+[points[-1]]
    for j in range(1,(1<<n)-1,4):
        p,d,r=points[j:j+3]
        b,e=p[1],r[1]
        assert b+e==3*d[1]
        assert b*e >= 2*d[1]**2
        assert Fraction(*r)-Fraction(*p)==Fraction(3,b*e)
        if j>=1:
            assert Fraction(*p)-Fraction(*points[j-1])==Fraction(1,b*points[j-1][1])
        checked+=1
pairs=[(r,s) for r in range(128) for s in range(1,128) if 2*(1<<(r+s))<3*(r+2)*(1+(s+1)*(r+2))]
assert [max(r for r,s in pairs if s==v) for v in range(1,6)] == [7,6,5,4,2]
assert max(s for r,s in pairs)==5
print(f'{checked:,} exact two-step Farey charts and {len(pairs)} admissible length pairs in the finite arithmetic check.')

