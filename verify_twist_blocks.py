"""Replay every block of the thirteen composite twist certificates from its Lean source."""
import json
from pathlib import Path
import re
from verify_even_twist_symbols import ch, path

root=Path(__file__).resolve().parent
ident='mo-191889.R1.H1.R1.H1.R2.H2.R1.H3'
source=root/'project-even-tunnell'/(ident+'.lean')
if not source.exists():
    source=root.parent/'client'/'proofs'/(ident+'.lean')
text=source.read_text()
data=json.loads((root/'even-twist-symbols.json').read_text())
rows=[(b,p,y) for b,p,y in data['twists'] if b!=p]
pattern=r'private theorem block(\d+):segment (\d+) (\d+) (\d+)=(-?\d+):='
blocks=[tuple(map(int,m.groups())) for m in re.finditer(pattern,text)]
count=0
for b,p,total in rows:
    done=acc=0
    for name,k,start,length,value in blocks:
        if k!=b:
            continue
        assert done==start==name and length==min(128,b-start)
        expected=sum(ch(a,p)*ch(a,b//p)*path(a,b) for a in range(start,start+length))
        assert expected==value
        done+=length
        acc+=value
        count+=1
    assert done==b and acc==total and total>0
assert len(rows)==13 and count==len(blocks)
print(f'{count} exact blocks covering {sum(b for b,_,_ in rows):,} summands replayed across all thirteen semiprimes.')

