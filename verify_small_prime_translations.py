from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

# For p>5 a fourth power is 1 modulo 240. With at most 75 large
# primes an admissible pair consists of its count and the small-prime sum.
shapes=defaultdict(list)
small=[16*a+81*b+625*c for a,b,c in product(range(2),repeat=3)]
for r in range(240):
    pairs=[((r-s)%240,s) for s in small if (r-s)%240<=75]
    base=min(s for _,s in pairs)
    key=tuple(sorted((k,s-base) for k,s in pairs))
    shapes[key].append((base,r))
relations=set()
for group in shapes.values():
    for (offset,r),(new,t) in combinations(sorted(group),2):
        relations.add((r,t,new-offset))
predicted={(r,r+64,544) for r in range(109,145)}|{(r,r+145,625) for r in range(78,95)}
assert relations==predicted
path=Path(__file__).with_name('fourth-power-residue-counts.tsv')
counts=dict(tuple(map(int,s.split())) for s in path.read_text().splitlines()[1:])
assert all(counts[t]==counts[r]+2 for r,t,offset in relations)
for r,t,offset in relations:
    assert [i for i in range(r+offset) if i%240==t]==[t,t+240]
    assert all(i not in small and i<7**4 for i in [t,t+240])
print(len(relations),'residue translations verified;',len(shapes),'distinct small-prime templates')

