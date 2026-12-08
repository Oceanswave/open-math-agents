"""Validate every row of the Lean aggregate against both full-range computations."""
from pathlib import Path
import csv,re
d=Path(__file__).resolve().parent
def read(name):
    with (d/name).open() as f:return list(csv.DictReader(f,delimiter='\t'))
rows=read('fourth-run-columns.tsv')
assert rows==read('fourth-run-words.tsv') and len(rows)==240
entries={}
def add(r,v):
    assert r not in entries and v==int(rows[r]['run_starts'])
    entries[r]=v
for f in d.glob('RunRows*Group*.lean'):
    for r,v in re.findall(r'\((\d+),(\d+)\)',f.read_text().split('set_option')[0]):add(int(r),int(v))
src=(d/'AdjacentColumnCounts224.lean').read_text()
for r,v in re.findall(r'\((\d+),(\d+)\)',src.split('def extra:',1)[1].split('theorem extra_exact')[0]):add(int(r),int(v))
remaining=sorted(set(range(240))-entries.keys())
assert remaining==list(range(81,89))+list(range(226,234))
total=sum(entries.values())
lower=sum(entries.get(r,max(0,int(row['missing'])-int(rows[r-1]['missing']))) for r,row in enumerate(rows))
assert len(entries)==224 and total==1851809829 and lower==2589515403
windows=read('boundary-windows.tsv')
for r in range(145,153):
    pieces=[x for x in windows if int(x['residue'])==r]
    assert sum(int(x['lost']) for x in pieces)==entries[r]
    assert sum(int(x['gained']) for x in pieces)==int(rows[r-1]['run_ends'])
print(f"{len(entries)} exact rows. Subtotal {total:,}. Global lower bound {lower:,}. Both finite run tables agree.")

