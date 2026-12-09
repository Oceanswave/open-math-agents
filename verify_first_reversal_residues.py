"""Check each discarded angular interval with rational arithmetic and retain the reported exceptions."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import chain,product
import json,re
import verify_full_farey_history as replay
from make_angle_certificates import build
from verify_arithmetic_split import cell

def check_angles(src,name,c):
    root=Path(__file__).resolve().parent
    assert build(str(root/src),name,c)==(root/(name+'.lean')).read_text()
    replay.C=c
    replay.stats.clear()
    records=json.loads((root/src).read_text())
    seen=set()
    retained=[]
    for e in records:
        t,p,s=e['age'],e['opposite'],e['future']
        key=(t,p,s)
        assert key not in seen
        seen.add(key)
        B=[(Q(a),Q(b)) for a,b in e['bands']]
        skipped=[]
        def visit(tokens,a,b):
            prefix=next(tokens)
            if prefix=='.keep':
                assert any(l<=a<=b<=u for l,u in B)
                skipped.append((a,b))
                return
            assert prefix=='('
            tag=next(tokens)
            if tag=='.done':
                w=replay.parse(tokens)
                replay.test(t,p,s,('node',w),a,b)
            else:
                assert tag=='.split'
                m=(a+b)/2
                visit(tokens,a,m);visit(tokens,m,b)
            assert next(tokens)==')'
        tokens=iter(re.findall(r'\[[^\]]*\]|\(|\)|[^()\s]+',e['witness']))
        visit(tokens,Q(0),Q(1))
        assert next(tokens,None) is None
        merged=[]
        for a,b in skipped:
            if merged and a==merged[-1][1]:merged[-1]=(merged[-1][0],b)
            else:merged.append((a,b))
        assert merged==B
        retained.extend((t,p,s,a,b) for a,b in B)
    assert seen==set(product(range(1,9),(False,True),(False,True)))
    print(c,dict(replay.stats),'retained bands',len(retained))
    return retained

def check_suffixes(bands):
    count=0
    for n in range(13,18):
        row=[(12,7)]
        for _ in range(n):row=[pair for a,b in row for pair in ((a,a+b),(a+b,b))]
        for h,(a,b) in enumerate(row):
            for s,d in ((True,b),(False,a)):
                x=Q(d,a+b)
                for j,(_,_,_,l,u) in enumerate(bands):
                    if l<=x<=u:
                        mod,r=((8192,544),(2048,1056))[j]
                        assert h%mod==(r if s else mod-1-r)
                        count+=1
    assert count>0
    return count

def check_hulls():
    rows=[(5,13,9,217,220),(9,215,11,863,863),(10,430,12,1723,1723),
        (14,6887,16,27551,27551),(16,27549,18,110197,110197)]
    for n,i,h,j,k in rows:
        M=2**n;z=Q(2*i+1,2*M);a,b,c,d=cell(n,i)
        l=max(Q(5,12),Q(i,M),Q(a,b));u=min(Q(3,7),Q(i+1,M),Q(c,d))
        a,b,*_=cell(h,j);c,d,*_=cell(h,k)
        A,B=Q(a,b),Q(c,d);v,w=Q(j,2**h),Q(k,2**h)
        assert any((w<A and v<=L and U<=B) or (B<v and A<=L and U<=w) for L,U in ((l,z),(z,u)))
    return len(rows)

if __name__=='__main__':
    ninth=check_angles('angles-ninth-12.json','NinthReversalAngles',Q(1,9))
    three=check_angles('angles-three-12.json','ThreeReversalAngles',Q(3,25))
    narrow=check_angles('angles-49-14.json','NarrowReversalAngles',Q(49,400))
    assert [{t for t,*_ in group} for group in (ninth,three,narrow)]==[{4,5,6},{4,5},{4}]
    assert sum(u-l for *_,l,u in narrow)==Q(7,16384)
    print(check_suffixes(narrow),'actual matching cell orientations checked;',check_hulls(),'single-hull witnesses.')
