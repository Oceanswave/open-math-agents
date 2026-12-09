"""Replay the printed Farey certificate over exact fractions, independently of its search."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import product
import re

C = Q(63,512)
stats = Counter()
def parse(tokens):
    name = next(tokens)
    if name in ('.emptyL','.emptyR'):
        return (name[1:],)
    assert name == '('
    tag = next(tokens)[1:]
    if tag == 'split':
        assert next(tokens) == '('
        mid = Q(next(tokens))
        assert next(tokens) == ')'
        args = (mid,parse(tokens),parse(tokens))
    elif tag == 'node':
        args = (parse(tokens),)
    elif tag == 'lin':
        args = tuple(int(next(tokens)) for _ in range(3))
    elif tag == 'advance':
        args = (parse(tokens),parse(tokens))
    elif tag in ('cut','probe'):
        args = (next(tokens),parse(tokens),parse(tokens))
    else:
        raise ValueError(tag)
    assert next(tokens) == ')'
    return (tag,*args)

def fan(t,p,s,a,b):
    old=lambda k: ((b+k)**2,(b+k)**2/2**k,a+k+C)
    new=lambda k: (-(a+k)**2,-(a+k)**2/2**k,C-b-k)
    l,r=1-b,1-a
    opp=(-l*l,r*r,C+l) if p else (r*r,-l*l,C-r)
    return [(1,0,C),(0,1,0),new(t),opp,(old if s else new)(6),*(old(k) for k in range(t))]

def test(t,p,s,expr,a,b):
    tag,*args=expr
    if tag=='split':
        m,l,r=args
        assert a<m<b
        test(t,p,s,l,a,m)
        test(t,p,s,r,m,b)
        return
    assert tag=='node'
    stats['intervals']+=1
    def older(v,w):return v[0]-w[0],v[1]-w[1],2*v[2]-w[2]
    def child(v,w):return v[0]+w[0],v[1]+w[1],Q(v[2]+w[2],2)
    def bounds(v):return sorted((v[0]+a*v[1],v[0]+b*v[1]))
    def cut(v,sg):
        ends=[max(Q(0),u) for u in bounds(v)]
        return (max(sg*u*u for u in ends),max(sg*v[2]*u*u for u in ends),C+min(sg*v[1]*u for u in ends))
    def walk(node,L,R,age,rows):
        kind,*xs=node
        if kind=='advance':
            assert age<=16
            walk(xs[0],older(L,R),R,age+1,rows)
            walk(xs[1],L,older(R,L),age+1,rows)
        elif kind in ('emptyL','emptyR'):
            assert bounds(L if kind=='emptyL' else R)[1]<=0
        elif kind=='lin':
            u,v,w=(rows[i] for i in xs)
            det=lambda A,B: A[0]*B[1]-B[0]*A[1]
            k=(det(v,w),det(w,u),det(u,v))
            assert min(k)>=0
            dots=[sum(x*y[j] for x,y in zip(k,(u,v,w))) for j in range(3)]
            assert dots[:2]==[0,0] and dots[2]>0
            stats['linear contradictions']+=1
        else:
            label,pos,neg=xs
            if kind=='cut':
                assert label in ('true','false')
                v=L if label=='true' else R
                ordered=v[2]>=0
            else:
                assert kind=='probe' and label[0]=='[' and label[-1]==']'
                path=label[1:-1].split(',') if label!='[]' else []
                l,r=L,R
                for bit in path:
                    assert bit in ('true','false')
                    if bit=='true':l=child(l,r)
                    else:r=child(l,r)
                v=child(l,r)
                ordered=len(path)<age and v[2]>=0
                stats['probes']+=1
            walk(pos,L,R,age,[cut(v,1)]+rows)
            if not ordered:walk(neg,L,R,age,[cut(v,-1)]+rows)
    walk(args[0],(1,-1,-1),(0,1,1),1,fan(t,p,s,a,b))

src=Path(__file__).with_name('Hist63x512.lean').read_text()
assert 'def historyFloor:ℚ:=63/512' in src
seen=set()
for t,p,s,term in re.findall(r'^private def fullHist([1-8])([01])([01]):HistoryIntervals:=(.+)$',src,re.M):
    tokens=iter(re.findall(r'\[[^\]]*\]|\(|\)|[^()\s]+',term))
    expr=parse(tokens)
    assert next(tokens,None) is None
    key=(int(t),int(p),int(s))
    assert key not in seen
    seen.add(key)
    test(*key,expr,Q(0),Q(1))
assert seen==set(product(range(1,9),range(2),range(2)))
assert stats=={'intervals':327,'linear contradictions':344,'probes':9},stats
assert Q(8,65)-C==Q(1,33280)
print('Exact replay passed for',dict(stats))
