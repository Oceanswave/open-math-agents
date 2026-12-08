"""Independent rational and binary-word checks for the continuant obstruction."""
import argparse,hashlib,itertools,subprocess,tempfile
from fractions import Fraction as F
from pathlib import Path
from verify_sliding_four import parse
base=Path(__file__).resolve().parent
rate=F(6227,5000)
def form(q,p):return min(1000000*q+366025*p,880663*q+644690*p)
def weight(r):return min(2*r,5) if r!=2 else 4
def check_cones():
    corners=[F(0),F(1000000-880663,644690-366025),F(1)]
    for r in (1,2,3):
        for slope in corners:
            q,p=slope.denominator,slope.numerator
            assert rate**weight(r)*form(q,p)<=form(r*q+p,q)
    assert rate**158>2**50
    for n in range(1,13):
        for word in itertools.product('01',repeat=n):
            rs=[len(list(g)) for _,g in itertools.groupby(word)]
            repeats=sum(max(r-2,0)+max(r-3,0) for r in rs)
            actual=sum(len(set(word[j:j+w]))==1 for w in (3,4) for j in range(n+1-w))
            Q,P=1,1
            for r in rs:Q,P=r*Q+P,Q
            score=sum(weight(r) for r in rs)
            assert repeats==actual and score+repeats==2*n and rate**score<=Q

def scan(prefix):
    meta=parse((base/'continuant-run-prefix.tsv').read_text())
    (bits,n,total,last),(peak,at),groups=meta
    assert bits==2286455625 and n==bits-3==sum(groups) and total==2*groups[0]+groups[1]==857411931
    assert last==0 and F(peak,at)<F(21,50) and parse((base/'sliding-four-prefix.tsv').read_text())[1]==groups
    with tempfile.TemporaryDirectory() as tmp:
        prog=Path(tmp)/'scan'
        subprocess.run(['c++','-std=c++17','-O3',str(base/'continuant_run_scan.cpp'),'-o',str(prog)],check=True)
        sample=''.join(f'{i:08b}' for i in range(256))+'1'*120
        small=Path(tmp)/'words'
        small.write_text(sample)
        (length,starts,total0,last0),peak0,_=parse(subprocess.check_output([prog,small],text=True))
        t=k=0;record=F(0)
        for j in range(len(sample)-3):
            t+=sum(len(set(sample[j:j+w]))==1 for w in (3,4))
            if 21*(j+1)<=50*t:k=j+1
            record=max(record,F(t,j+1))
        assert (length,starts,total0,last0)==(len(sample),len(sample)-3,t,k) and F(*peak0)==record
        if prefix:
            with Path(prefix).open('rb') as src:
                assert hashlib.file_digest(src,'sha256').hexdigest()=='000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3'
            assert parse(subprocess.check_output([prog,prefix],text=True))==meta
    print('Verified all cone bounds, all binary words through length 12, and prefix statistics.',peak,at)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--prefix')
    check_cones()
    scan(parser.parse_args().prefix)

