"""Verify every reduction, terminal proof, and eligible Gaussian chart in this interval."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import re

p = Path(__file__).resolve().parent
spec = json.loads((p/'tree.json').read_text())
splits = set(spec['reductions'])
leaves = {key:(lo,hi) for lo,hi,key,_ in spec['leaves']}
seen = set()
low, high = map(int,p.name.removeprefix('project-cofactors-').split('-'))
high += 1
small = list(range(high))
for i in range(2,isqrt(high-1)+1):
    if small[i]==i:
        for j in range(i*i,high,i):
            if small[j]==j:
                small[j]=i

def admissible(k):
    while k>1 and small[k]%8==1:
        k//=small[k]
    return k==1

eligible = {k for k in range(low,high) if admissible(k)}

def walk(target,lo,hi):
    key = target+'.R1' if target+'.R1' in splits else target
    assert key not in seen
    seen.add(key)
    kind = 'reductions' if key in splits else 'proofs'
    rel = kind+'/'+key+'.lean'
    report = json.loads((p/'verdicts'/(key+'.json')).read_text())
    assert report['file']==rel and report['verdict']=='accepted' and not report['errors']
    audit = report['log'].rsplit('depends on axioms:',1)[1].strip()
    assert set(re.findall(r'[A-Za-z][\w.]*',audit)) <= {'propext','Classical.choice','Quot.sound'}
    s = (p/rel).read_text()
    if key in splits:
        children = [(int(j),int(l),int(h)) for j,l,h in re.findall(r'^def H(\d+) : Prop := ∀ b k x y:ℕ,(\d+)≤k → k<(\d+) →',s,re.M)]
        assert [j for j,_,_ in children] == list(range(1,len(report['hypotheses'])+1))
        assert children[0][1]==lo and children[-1][2]==hi
        assert all(l<h for _,l,h in children) and all(a[2]==b[1] for a,b in zip(children,children[1:]))
        for j,l,h in children:
            walk(key+'.H'+str(j),l,h)
        return
    assert leaves[key]==(lo,hi)
    body = s.split('theorem OMA.solution')[1]
    blocks = [(int(a),int(b)) for a,b in re.findall(r'(?:exact |PowerfulCofactorCharts\.Fused\.)exclude(\d+)to(\d+) ',body)]
    if (lo,hi)==(337,769):
        assert 'in_choices (k:=k) choices337' in body
    else:
        assert blocks and blocks[0][0]==lo and blocks[-1][1]==hi
        assert all(l<h for l,h in blocks) and all(a[1]==b[0] for a,b in zip(blocks,blocks[1:]))
    keys = [int(k) for k in re.findall(r'apply (?:Fused)?Cofactor(\d+)\.excluded',s)]
    assert len(keys)==len(set(keys)) and set(keys)==eligible.intersection(range(lo,hi)),(lo,hi,keys)

walk(min(splits,key=len).rsplit('.R',1)[0],low,high)
assert seen==splits|set(leaves)
for row in (p/'sha256.txt').read_text().splitlines():
    digest,rel = row.split('  ',1)
    assert digest==sha256((p/rel).read_bytes()).hexdigest(),rel
print(f'{len(splits)} reductions and {len(leaves)} terminal proofs cover all {len(eligible):,} eligible cofactors in [{low:,}, {high:,}).')

