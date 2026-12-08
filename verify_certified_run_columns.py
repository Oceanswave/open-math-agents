"""Compare the exact Lean entries, both independent boundary counts, and the aggregate bound."""
from pathlib import Path
from csv import DictReader
import re
d=Path(__file__).resolve().parent
rows=list(DictReader((d/'fourth-run-columns.tsv').open(),delimiter='\t'))
assert len(rows)==240
checked={}
for path in sorted(d.glob('RunRows*Group*.lean')):
    pairs=re.findall(r'\((\d+),(\d+)\)',path.read_text().split('set_option')[0])
    for a,b in pairs:
        r=int(a);v=int(b)
        assert r not in checked and v==int(rows[r]['run_starts'])
        checked[r]=v
assert len(checked)==122 and sum(checked.values())==60263957
assert set(range(240))-checked.keys()==set(range(45,90))|set(range(126,154))|set(range(190,235))
est=[checked.get(i,max(0,int(row['missing'])-int(rows[i-1]['missing']))) for i,row in enumerate(rows)]
assert sum(est)==2520521473
assert sum(int(row['run_starts']) for row in rows)==2840984453
print("122 exact columns, 60,263,957 starts, 2,520,521,473 certified global lower bound.")

