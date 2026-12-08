"""Check the 240 exact first moments, or reproduce them with two independent bitset programs."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import gzip
root=Path(__file__).resolve().parent
def read(path):
    with path.open() as src:
        return [tuple(map(int,(r['residue'],r['count'],r['index_sum'],r['value_sum']))) for r in DictReader(src,delimiter='\t')]
rows=read(root/'fourth-exception-moments.tsv')
counts={}
with gzip.open(root/'finite-replay'/'chunk-counts.tsv.gz','rt') as src:
    for line in src:
        r,_,_,count=map(int,line.split())
        counts[r]=counts.get(r,0)+count
assert [r for r,_,_,_ in rows]==list(range(240))
assert all(counts[r]==c and total==240*i+r*c for r,c,i,total in rows)
for a,b,e in [(109,144,64),(78,94,145)]:
    for r in range(a,b+1):
        _,c,i,total=rows[r]
        s,cc,ii,tt=rows[r+e]
        assert cc==c+2 and ii==i+2*c+1
        assert tt==total+(480+e)*c+240+2*s
assert [sum(row[3] for row in rows if row[0]%2==p) for p in (0,1)]==[1193998633316701066704,1192688994333982926357]
assert sum(row[3] for row in rows)==2386687627650683993061
parser=ArgumentParser(description=__doc__)
parser.add_argument('--replay',action='store_true')
if parser.parse_args().replay:
    with TemporaryDirectory() as tmp:
        cwd=Path(tmp)
        for name,link in [('fourth_sum_moments',['-lgmpxx','-lgmp']),('fourth_moment_words',[])]:
            run(['c++','-std=c++20','-O3','-march=native',str(root/(name+'.cpp')),*link,'-o',str(cwd/name)],check=True)
        run([cwd/'fourth_sum_moments','340250525752','gmp-chunks.tsv','gmp.tsv'],cwd=cwd,check=True)
        run([cwd/'fourth_moment_words','340250525752'],cwd=cwd,check=True)
        assert read(cwd/'gmp.tsv')==rows
        words=[tuple(map(int,line.split())) for line in (cwd/'moment-reference-values.tsv').read_text().splitlines()]
        assert words==[row[:3] for row in rows]
        assert (cwd/'gmp-chunks.tsv').read_bytes()==(cwd/'moment-reference-chunks.tsv').read_bytes()
print('240 columns, 53 translation identities, total',sum(row[3] for row in rows))

