"""Compare the 203 kernel-proved run counts against the two full-range tables."""
from pathlib import Path
import csv,re
d=Path(__file__).resolve().parent
def read(s):return list(csv.DictReader((d/s).open(),delimiter='\t'))
rows=read('fourth-run-columns.tsv')
other=read('fourth-run-words.tsv')
assert len(rows)==len(other)==240
assert all(row==ref for row,ref in zip(rows,other))
entries=[]
for f in sorted(d.glob('RunRows*Group*.lean')):
    entries+=list(map(lambda p:tuple(map(int,p)),re.findall(r'\((\d+),(\d+)\)',f.read_text().split('set_option')[0])))
new=[]
for k in range(29,60):
    src=(d/f'PureRunBoundary{k}.lean').read_text()
    for r,v in re.findall(r'theorem count(\d+):\(classStarts \d+\).card=(\d+)',src):new.append((int(r),int(v)))
entries+=new
assert len(entries)==len(dict(entries))==203 and len(new)==81
for r,v in entries:assert int(rows[r]['run_starts'])==v
census=dict(entries)
lower=sum(census.get(r,max(0,int(z['missing'])-int(rows[r-1]['missing']))) for r,z in enumerate(rows))
assert lower==2540711866 and sum(census.values())==1170113040
print(f"203 distinct rows, including 81 adjacent-band counts. Subtotal {sum(census.values()):,}. Global lower bound {lower:,}.")

