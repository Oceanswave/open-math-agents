"""Independently add the 19 hard residue classes from the complete GMP census."""
from pathlib import Path
import gzip

root = Path(__file__).resolve().parent
groups = [
    {81:820736525, 82:890916797, 83:965891219, 226:820736527, 227:890916799, 228:965891221},
    {84:1045638562, 85:1123960583, 229:1045638564, 230:1123960585},
    {86:1076230561, 87:226463300, 231:1076230563, 232:226463302},
    {88:3034186, 89:749106, 153:749108, 233:3034188, 234:749108},
]
expected = [5355089088,4339198294,2605387726,8315696]
numbers = {}
seen = set()
with gzip.open(root/'finite-replay/chunk-counts.tsv.gz', 'rt') as stream:
    for line in stream:
        r,index,width,missing = map(int,line.split())
        assert (r,index) not in seen and width>0 and 0<=missing<=width
        seen.add((r,index))
        numbers[r] = numbers.get(r,0)+missing
for g,subtotal in zip(groups,expected):
    assert all(numbers[r]==v for r,v in g.items()) and sum(g.values())==subtotal
assert len({r for group in groups for r in group})==19
print('19 residues:',*expected,'total',sum(expected))
assert sum(numbers.values())==31332338304
print('All 240 residues:',sum(numbers.values()))
