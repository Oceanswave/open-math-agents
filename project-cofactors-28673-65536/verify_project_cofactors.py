"""Check the complete lower cofactor subtree, including each individual Gaussian chart."""
from hashlib import sha256
from pathlib import Path
from math import isqrt
import json, re

p=Path(__file__).resolve().parent
spec=json.loads((p/'tree.json').read_text())
splits=set(spec['reductions'])
ranges={row[2]:(row[0],row[1]) for row in spec['leaves']}
visited=set()
def walk(target):
    split=target+'.R1'
    name=split if split in splits else target
    assert name not in visited
    visited.add(name)
    typ='reductions' if name==split else 'proofs'
    rel=typ+'/'+name+'.lean'
    report=json.loads((p/'verdicts'/(name+'.json')).read_text())
    assert report['file']==rel and report['verdict']=='accepted' and not report['errors']
    audit=report['log'].rsplit('depends on axioms:',1)[1].strip()
    assert set(re.findall(r'[A-Za-z][\w.]*',audit))<={'propext','Classical.choice','Quot.sound'}
    s=(p/rel).read_text()
    if typ=='reductions':
        slots=re.findall(r'^def H(\d+) : Prop',s,re.M)
        assert slots==[str(i+1) for i in range(len(report['hypotheses']))]
        for i in slots:walk(name+'.H'+i)
    else:
        lo,hi=ranges[name]
        assert 'theorem OMA.solution' in s
        blocks=[(int(a),int(b)) for a,b in re.findall(r'exact exclude(\d+)to(\d+) \(by omega\)',s)]
        assert blocks==[(a,a+256) for a in range(lo,hi,256)]
        seen={int(k) for k in re.findall(r'apply FusedCofactor(\d+)\.excluded',s)}
        assert seen=={k for k in eligible if lo<=k<hi},(lo,hi,len(seen))

rows=sorted(ranges.values())
low,high=rows[0][0],rows[-1][1]
assert (low,high)==(28673,65537) and all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
small=list(range(high))
for i in range(2,isqrt(high-1)+1):
    if small[i]==i:
        for j in range(i*i,high,i):
            if small[j]==j:small[j]=i
eligible=[]
for k in range(low,high):
    n=k
    while n>1 and small[n]%8==1:n//=small[n]
    if n==1:eligible.append(k)
walk(min(splits,key=len).rsplit('.R',1)[0])
assert visited==splits|set(ranges)
for line in (p/'sha256.txt').read_text().splitlines():
    digest,path=line.split('  ',1)
    assert digest==sha256((p/path).read_bytes()).hexdigest(),path
print(f'{len(splits)} reductions, {len(ranges)} terminal proofs, {len(eligible)} admissible cofactors across [{low},{high}).')

