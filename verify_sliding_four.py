"""Check all 256 integer inequalities, the periodic example, and optionally the full prefix."""
import argparse,hashlib,json,subprocess,tempfile
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parent

def matrix(bits):
    a,b,c,d=1,0,0,1
    for bit in bits:
        if bit=='0':c,d=c+a,b+d
        else:a,b=a+c,b+d
    return a,b,c,d

def example():
    state=0;bits='';excursions={0:'0'*57+'100'*57,3:'1'*57+'011'*57}
    for bit in '01011100':
        for v in excursions.pop(state,'')+bit:
            state=(2*state+int(v))%4
            bits+=v
    assert not excursions and state==0 and len(bits)==464
    w=bits+bits[:2]
    counts=Counter(w[i:i+3] for i in range(len(bits)))
    assert len(counts)==8 and set(counts.values())=={58}
    a,b,c,d=matrix(bits)
    assert max(a+b,c+d)<=2**231
    assert str(int(bits,2)) in (root/'SlidingThreeCounterexample.lean').read_text()

def stats(bits,g):
    counts=[0]*8
    score=last=0
    for i in range(len(bits)-3):
        j=int(bits[i:i+4],2)
        idx=min(j,15-j)
        counts[idx]+=1;score+=g[idx]
        if score<=512*(i+1):last=i+1
    return [len(bits),max(0,len(bits)-3),score,last],counts

def parse(text):
    return tuple([int(k) for k in l.split()] for l in text.strip().splitlines())

def run(prefix):
    data=json.loads((root/'sliding-eight-potential.json').read_text())
    g,h=data['g'],data['h']
    assert data['k']==4 and data['L']==8 and data['scale']==64 and g==g[::-1]
    assert sum(g[:8])==4123 and max(h)==947 and min(h)==0
    for j in range(256):
        a,b,c,d=matrix(f'{j:08b}')
        assert a*d-b*c==1
        gain=(1+4*b*c)**64
        assert g[j//16]+h[j//2] <= gain.bit_length()-1+h[j%128]
    example()
    measured=parse((root/'sliding-four-prefix.tsv').read_text())
    (bits,n,e,last),cnt=measured
    assert bits==2286455625 and n==bits-3==sum(cnt) and e==sum(a*b for a,b in zip(g,cnt))
    assert e-512*n==7720416701 and last==4730
    with tempfile.TemporaryDirectory() as tmp:
        binpath=Path(tmp)/'scan'
        subprocess.run(['c++','-std=c++17','-O3',str(root/'sliding_four_scan.cpp'),'-o',str(binpath)],check=True)
        sample=''.join(f'{j:08b}' for j in range(256))+'0'*29
        small=Path(tmp)/'sample'
        small.write_text(sample)
        assert parse(subprocess.check_output([binpath,small],text=True))==stats(sample,g)
        if prefix:
            with prefix.open('rb') as f:digest=hashlib.file_digest(f,'sha256').hexdigest()
            assert digest=="000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3"
            assert parse(subprocess.check_output([binpath,prefix],text=True))==measured
    print('Verified all 256 potential inequalities and the uniform period of 464 bits.'+
          (' Replayed the complete shared prefix.' if prefix else ' Checked prefix metadata and a scanner test.'))
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--prefix',type=Path)
    run(ap.parse_args().prefix)

