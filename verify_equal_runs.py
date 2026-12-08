"""Verify the integer certificate for constant triples and quadruples."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import subprocess
from verify_sliding_four import matrix,parse
root=Path(__file__).resolve().parent

def check(prefix):
    cert=json.loads((root/'equal-runs-14.json').read_text())
    L,scale,base,penalty=(cert[k] for k in ('L','scale','base','penalty'))
    h=cert['potential']
    assert (L,scale,base,penalty)==(14,64,1106,553) and len(h)==8192
    assert all(isinstance(v,int) and 0<=v<=4522 for v in h)
    assert (base-scale*L)*8>3*penalty
    for j in range(1<<L):
        digits=f'{j:014b}'
        a,b,c,d=matrix(digits)
        count=int(len(set(digits[:3]))==1)+int(len(set(digits[:4]))==1)
        assert a*d-b*c==1
        assert base-penalty*count+h[j//2]<=((1+4*b*c)**scale).bit_length()-1+h[j%8192]
    measured=parse((root/'equal-run-prefix.tsv').read_text())
    (bits,n,total,last),counts=measured
    assert n==bits-3==sum(counts)==2286455622 and total==2*counts[0]+counts[1]==857411931
    assert last==13048 and counts==parse((root/'sliding-four-prefix.tsv').read_text())[1]
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/'scan'
        subprocess.run(['c++','-O3','-std=c++17',str(root/'equal_run_scan.cpp'),'-o',str(binary)],check=True)
        sample=''.join(f'{j:09b}' for j in range(512))+'1'*95
        path=Path(tmp)/'sample'
        path.write_text(sample)
        vals=[int(len(set(sample[i:i+3]))==1)+int(len(set(sample[i:i+4]))==1) for i in range(len(sample)-3)]
        t=k=0
        for i,val in enumerate(vals,1):
            t+=val
            if 210*i<=553*t:k=i
        assert parse(subprocess.check_output([binary,path],text=True))[0]==[len(sample),len(vals),sum(vals),k]
        if prefix:
            with Path(prefix).open('rb') as source: assert hashlib.file_digest(source,'sha256').hexdigest()=='000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3'
            assert parse(subprocess.check_output([binary,prefix],text=True))==measured
    print('Verified all 16,384 overlap inequalities and all-equal window counts. Prefix deficit',210*n-553*total)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--prefix')
    check(parser.parse_args().prefix)

