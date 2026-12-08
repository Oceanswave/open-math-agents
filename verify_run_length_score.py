from fractions import Fraction as F
from itertools import groupby,product
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,hashlib,re,subprocess
p=Path(__file__).resolve().parent
def parse(text):
    return [tuple(map(int,line.split())) for line in text.splitlines()]
weights=tuple(map(int,(p/'run-length-weights.txt').read_text().split()))
table=tuple(map(int,re.search(r':= #\[([^\]]+)\]',(p/'RunLengthGrid.lean').read_text())[1].split(',')))
assert weights==table and len(weights)==65
for r in range(1,65):
    g=F(124544,100000)**(2*r) if r<3 else (r+F(173205,100000))/F(124546,100000)**2
    assert 2**weights[r]<=g**128<2**(weights[r]+1)
def stats(word):
    hist=[0]*65
    rs=[len(list(g)) for _,g in groupby(word)]
    for r in rs: hist[min(r,64)]+=1
    total=sum(w*h for w,h in zip(weights,hist))
    score=worst=lowest=last=0
    n=0
    for r in rs:
        for i in range(1,r+1):
            gap=score+weights[min(i,64)]-64*(n+i)
            if gap<=0:last=n+i
            if gap<worst:worst,lowest=gap,n+i
        n+=r;score+=weights[min(r,64)]
    return [(len(word),len(rs),total,total-64*len(word),last,worst,lowest,max(rs,default=0)),tuple(hist[1:])]
def verify(prefix=None):
    actual=parse((p/'run-length-prefix.tsv').read_text())
    (n,runs,score,gap,last,low,at,longest),hist=actual
    assert n==2286455625 and runs==sum(hist) and longest==31 and score==sum(a*b for a,b in zip(hist,weights[1:]))
    assert sum(i*x for i,x in enumerate(hist,1))==n and gap==score-64*n==13777210589 and (last,low,at)==(0,0,0)
    for nsmall in range(1,13):
        for w in product('01',repeat=nsmall):
            Q=P=1;u=0
            for _,g in groupby(w):
                r=len(list(g));Q,P=r*Q+P,Q;u+=weights[min(r,64)]
            assert 2**u<=Q**128
    with TemporaryDirectory() as d:
        exe=Path(d)/'scan'
        subprocess.run(['c++','-std=c++17','-O3',str(p/'run_length_scan.cpp'),'-o',str(exe)],check=True)
        sample=Path(d)/'sample'
        for word in ['','0'*140,'01'*85,''.join(f'{i:08b}' for i in range(256))+'0'*100+'1'*321]:
            sample.write_text(word)
            assert parse(subprocess.check_output([exe,sample,p/'run-length-weights.txt'],text=True))==stats(word)
        if prefix:
            with Path(prefix).open('rb') as stream:
                assert hashlib.file_digest(stream,'sha256').hexdigest()=='000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3'
            assert parse(subprocess.check_output([exe,prefix,p/'run-length-weights.txt'],text=True))==actual
    print('Checked 64 exact rational weights, all words through length 12, and the published histogram. Final excess:',gap)
if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('--prefix')
    verify(args.parse_args().prefix)

