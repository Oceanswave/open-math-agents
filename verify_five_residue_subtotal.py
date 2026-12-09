"""Recompute the five-class subtotal from the independent GMP program's complete chunk census."""
import gzip
from pathlib import Path
root=Path(__file__).resolve().parent
expected={88:3034186,89:749106,153:749108,233:3034188,234:749108}
totals=dict.fromkeys(expected,0)
with gzip.open(root/'finite-replay/chunk-counts.tsv.gz','rt') as rows:
    for line in rows:
        r,_,_,missing=map(int,line.split())
        if r in totals:totals[r]+=missing
assert totals==expected and sum(totals.values())==8315696
print(totals,'total',sum(totals.values()))
