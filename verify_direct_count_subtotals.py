"""Reassemble the two direct project counts from independent chunk populations."""
import gzip
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parent
counts=Counter()
with gzip.open(root/'finite-replay'/'chunk-counts.tsv.gz','rt') as f:
    for line in f:
        r,_,_,n=map(int,line.split())
        counts[r]+=n
A={r for r in range(240) if r<=67 or 90<=r<=144 or 154<=r<=212 or 235<=r<=239}
B={r for r in range(240) if 68<=r<=80 or 213<=r<=225}
assert len(A)==187 and len(B)==26 and A.isdisjoint(B)
assert [sum(counts[i] for i in group) for group in (A,B,A|B)]==[5484474704,12160353750,17644828454]
print('Independent chunk sums agree across 187 and 26 classes. Combined total 17,644,828,454.')
