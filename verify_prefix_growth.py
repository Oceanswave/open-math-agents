"""Check the prefix statistics and block growth certificate. --prefix replays every block."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from random import Random
from subprocess import check_output, run
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
expected_hash="000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3"
def reference(bits):
    counts=[0]*32
    last=0
    for start in range(0,len(bits)-4,5):
        counts[int(bits[start:start+5],2)]+=1
        if 161*min(counts)<5*(start//5+1):
            last=start//5+1
    gain=0
    for start in range(0,len(bits)-1023,1024):
        a,b,c,d=1,0,0,1
        for value in bits[start:start+1024]:
            if value==48:
                c,d=a+c,b+d
            else:
                a,b=a+c,b+d
        assert a*d-b*c==1
        gain+=(1+4*b*c).bit_length()-1
    return counts,last,gain

def digest(path):
    h=sha256()
    with path.open('rb') as f:
        for piece in iter(lambda:f.read(4<<20),b''):
            h.update(piece)
    return h.hexdigest()
def numbers(binfile,p):
    return check_output([binfile,p],text=True)

def verify(prefix=None):
    cert=list(map(int,(root/'prefix-gain-1024.txt').read_text().split()))
    assert cert==[2286455625,2232866,841,2611642638]
    assert cert[1]*1024+cert[2]==cert[0] and cert[0]<cert[3]
    ref=(root/'base32-prefix-metrics.txt').read_text()
    lines=ref.splitlines()
    counts=list(map(int,lines[2].split()[1:]))
    assert len(counts)==32 and sum(counts)==457291125
    assert min(counts)==14280269 and lines[1]=='last rare prefix 4298391'
    assert lines[-1]=='161 times minimum '+str(161*min(counts))
    with TemporaryDirectory() as tmpdir:
        tmp=Path(tmpdir)
        for name in ['base32_prefix_scan','prefix_gain_scan']:
            run(['c++','-O3','-std=c++20',str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(tmp/name)],check=True)
        rng=Random(191889)
        cases=[b'0'*5120,b'10'*2560,bytes(48+rng.randrange(2) for _ in range(32770))]
        for bits in cases:
            p=tmp/'short';p.write_bytes(bits)
            counts,last,g=reference(bits)
            text=numbers(tmp/'base32_prefix_scan',p).splitlines()
            assert list(map(int,text[2].split()[1:]))==counts and int(text[1].split()[-1])==last
            assert list(map(int,numbers(tmp/'prefix_gain_scan',p).split()))==[len(bits),len(bits)//1024,len(bits)%1024,g]
        if prefix:
            assert digest(prefix)==expected_hash,"prefix hash mismatch"
            assert numbers(tmp/'base32_prefix_scan',prefix)==ref
            assert list(map(int,numbers(tmp/'prefix_gain_scan',prefix).split()))==cert
    print("Checked integer block bounds and prefix statistics"+(" on the full 2,286,455,625-bit replay" if prefix else " on reproducible test words and cached claims"))
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefix',type=Path)
    verify(parser.parse_args().prefix)

