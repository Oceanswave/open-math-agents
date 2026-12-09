"""Check each printed block against an independent square-residue character and cusp walk."""
from pathlib import Path
import json,re
from verify_even_twist_symbols import ch,path
p=Path(__file__).resolve().parent
base='mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H'
def replay(ids):
    values={b:v for b,pr,v in json.loads((p/'even-twist-symbols.json').read_text())['twists'] if b==pr}
    got=set();blocks=count=0
    for ident in ids:
        name=base+ident+'.lean'
        file=p/'project-even-tunnell'/name
        if not file.is_file():file=p.parent/'client'/'proofs'/name
        src=file.read_text()
        assert 'theorem half_twist ' in src
        for m in re.finditer(r'namespace Value(\d+)\n(.*?)end Value\1',src,re.S):
            b=int(m[1]);assert b in values and b not in got
            got.add(b);offset=1;acc=0
            for h in re.finditer(r'private theorem block(\d+):segment (\d+) (\d+) (\d+)=(-?\d+):=',m[2]):
                label,bb,start,width,want=map(int,h.groups())
                assert b==bb and start==offset==label and width==min(128,1+b//2-start)
                total=sum(ch(a,b)*path(a,b) for a in range(start,start+width))
                assert total==want
                offset+=width;acc+=want;count+=width;blocks+=1
            assert offset==1+b//2 and 2*acc==values[b]>0
    print(f'{len(got)} prime twists, {blocks:,} exact blocks and {count:,} half-sum terms verified.')
    return got,blocks,count
if __name__=='__main__':
    got,blocks,count=replay(['3'])
    assert (len(got),min(got),max(got),blocks,count)==(37,7129,8521,1147,144520)
