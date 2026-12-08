"""Sum the independently published chunk populations and compare all 240 residue totals."""
from collections import Counter
from csv import DictReader
import gzip
from pathlib import Path

root = Path(__file__).resolve().parent
by_residue = Counter()
with gzip.open(root/'finite-replay'/'chunk-counts.tsv.gz','rt') as stream:
    for line in stream:
        residue, _, _, missing = map(int,line.split())
        by_residue[residue] += missing
with (root/'fourth-power-residue-counts.tsv').open() as stream:
    actual = {int(r['residue_mod_240']):int(r['missing_positive_integers'])
              for r in DictReader(stream,delimiter='\t')}
assert set(actual) == set(range(240)) and actual == by_residue
parity = [sum(v for r,v in actual.items() if r%2 == k) for k in (0,1)]
assert parity == [15679813863,15652524441] and sum(parity) == 31332338304
print('240 residues agree. Even',parity[0],'odd',parity[1])

