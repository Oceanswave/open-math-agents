from math import isqrt

length=167272
total=0
starts=set()
primes=[p for p in range(2,402) if all(p%d for d in range(2,isqrt(p)+1))]
for p in primes:
    w=p**4
    assert w<=total+length+1
    candidates=starts|{x+w for x in starts}|{total+1}
    new={x for x in candidates if (x>total or x in starts) and
         (x+length<=w or w<=x and x-w in starts)}
    total+=w
    starts=new
assert total==360832085598
low=sorted(x for x in starts if x<=340250525752)
assert low==[540009,1463530,2414170]
small={0}
for p in primes:
    if p>=41:break
    small|={x+p**4 for x in small}
for x in low:
    assert x+length<=41**4 and all(not x<=v<x+length for v in small)
    assert {x-1,x+length}<=small
print(f'Three maximal runs of length {length:,}, starting at {low}.')

