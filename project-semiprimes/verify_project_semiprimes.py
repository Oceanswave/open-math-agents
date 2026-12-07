"""Verify project file coverage, checker verdicts, and the eligible prime-pair census."""
from bisect import bisect_left,bisect_right
from hashlib import sha256
from pathlib import Path
import json,math,re

ROOT=Path(__file__).resolve().parent
spec=json.loads((ROOT/'tree.json').read_text())
reductions=set(spec['reductions'])
leaves={row[2] for row in spec['leaves']}
start='mo-191889.R1.H3.R1.H2.R2.H1.R1.H2'
seen=set()

def verify(target):
    split=target+'.R1'
    if split in reductions:
        name=split
        kind='reductions'
    else:
        assert target in leaves,target
        name=target
        kind='proofs'
    assert name not in seen
    seen.add(name)
    path=kind+'/'+name+'.lean'
    report=json.loads((ROOT/'verdicts'/(name+'.json')).read_text())
    assert report['file']==path and report['verdict']=='accepted' and not report['errors']
    audit=report['log'].split('depends on axioms:')[-1].strip()
    assert set(re.findall(r'[A-Za-z][\w.]*',audit)) <= {'propext','Classical.choice','Quot.sound'}
    source=(ROOT/path).read_text()
    if kind=='reductions':
        slots=re.findall(r'^def H(\d+) : Prop',source,re.M)
        assert slots==[str(i+1) for i in range(len(report['hypotheses']))]
        for i in slots:verify(name+'.H'+i)
    else:
        assert 'theorem OMA.solution' in source

verify(start)
assert seen==reductions|leaves and len(reductions)==21 and len(leaves)==32
rows=sorted(spec['leaves'])
assert rows[0][0]==20480 and rows[-1][1]==175104
assert all(r[1]==s[0] for r,s in zip(rows,rows[1:]))
assert len({r[2] for r in rows})==len(rows)
flags=bytearray([1])*175001
flags[0:2]=b'\x00\x00'
for i in range(2,math.isqrt(175000)+1):
    if flags[i]:
        flags[i*i::i]=b'\x00'*((175000-i*i)//i+1)
by_mod={r:[i for i in range(r,39428,16) if flags[i]] for r in (1,9)}
total=0
for lo,hi,_ in rows:
    for d in range(lo,min(hi,175001)):
        if not flags[d] or d%8!=1:continue
        eligible=by_mod[d%16]
        total+=max(0,bisect_right(eligible,min(d-1,1554494099//d))-bisect_left(eligible,(1520417+d-1)//d))
assert total==883603
for entry in (ROOT/'sha256.txt').read_text().splitlines():
    digest,path=entry.split('  ',1)
    assert sha256((ROOT/path).read_bytes()).hexdigest()==digest,path
print(f"Verified {len(reductions)} reductions, {len(leaves)} terminal proofs, and {total:,} eligible prime pairs.")

