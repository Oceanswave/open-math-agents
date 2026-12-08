"""Replay integer run boundaries by residue and compare exact counts."""
import argparse,csv,subprocess,tempfile
from pathlib import Path
from math import isqrt
base=Path(__file__).resolve().parent
def read(file):
    with file.open() as src:return [tuple(map(int,row)) for row in list(csv.reader(src,delimiter='\t'))[1:]]
rows=read(base/'fourth-run-columns.tsv')
assert len(rows)==240
class_data=read(base/'fourth-exception-moments.tsv')
for i,(r,c,s,e) in enumerate(rows):
    assert r==i and c==class_data[i][1]
    assert c-rows[i-1][1]==s-rows[i-1][3]
assert sum(s for r,c,s,e in rows)==sum(e for r,c,s,e in rows)==2840984453
assert sum(max(0,c-rows[r-1][1]) for r,c,s,e in rows)==2504692268
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--full',action='store_true')
args=parser.parse_args()
with tempfile.TemporaryDirectory() as tmp:
    cwd=Path(tmp)
    for src,libs in [('fourth_exception_runs',['-lgmpxx','-lgmp']),('fourth_run_words',[])]:
        subprocess.run(['c++','-std=c++20','-O3',str(base/(src+'.cpp')),*libs,'-o',str(cwd/src)],check=True)
    def compare(n):
        subprocess.run([cwd/'fourth_exception_runs',str(n),cwd/'gmp.tsv'],check=True)
        with (cwd/'word.tsv').open('w') as out:
            subprocess.run([cwd/'fourth_run_words',str(n)],stdout=out,stderr=subprocess.DEVNULL,check=True)
        assert (cwd/'gmp.tsv').read_bytes()==(cwd/'word.tsv').read_bytes()
        return read(cwd/'word.tsv')
    n=2000000
    mask=(1<<(n+1))-1;word=1
    for p in range(2,isqrt(isqrt(n))+1):
        if all(p%q for q in range(2,isqrt(p)+1)):word=(word|(word<<p**4))&mask
    missing=mask^word
    small=compare(n)
    for i,w in enumerate((missing,missing&~(missing<<1),missing&~(missing>>1)),1):
        counts=[0]*240
        for j,byte in enumerate(w.to_bytes((n+8)//8,'little')):
            while byte:
                bit=byte&-byte
                counts[(8*j+bit.bit_length()-1)%240]+=1
                byte-=bit
        assert counts==[r[i] for r in small]
    if args.full:assert compare(340250525752)==rows
print('240 boundary identities, a certified lower bound of 2,504,692,268, and a computed count of 2,840,984,453.')

