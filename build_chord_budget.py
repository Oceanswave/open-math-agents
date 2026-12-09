"""Split the kernel replay at small subtrees while deriving the aggregate proof structurally."""
from pathlib import Path
from functools import cache
P,Q=27,100
@cache
def tree(w,hist,depth):
    a,b,c,d=w
    m=(a*c,a*d+b*c,b*d)
    below=lambda l,r:all(Q*x<=P*y for x,y in zip(l,r))
    if any(below(m,v) or below(v,m) for v in hist): return 1
    assert depth
    next_hist=tuple(tuple(2*x for x in v) for v in (m,*hist))
    A=(a,b,a+c,b+d);B=(a+c,b+d,c,d)
    return 1+tree(A,next_hist,depth-1)+tree(B,next_hist,depth-1)
out=['import FareyChordOscillation','namespace MinkowskiSeparation.ChordOscillation']
def term(v):return '⟨'+','.join(map(str,v))+'⟩'
labels=[]
def emit(w,hist,k):
    nodes=tree(w,hist,k);a,b,c,d=w
    if nodes>220:
        m=(a*c,a*d+b*c,b*d)
        nh=tuple(tuple(2*x for x in v) for v in (m,*hist))
        L=emit((a,b,a+c,b+d),nh,k-1);R=emit((a+c,b+d,c,d),nh,k-1)
        proof='by\n  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨'+L+','+R+'⟩))'
    else:proof='by decide +kernel'
    name='chord'+str(len(labels));labels.append(name)
    out.extend(['set_option maxRecDepth 15000 in','set_option maxHeartbeats 1200000 in','private theorem '+name+' : clear '+term(w)+' ['+','.join(term(v) for v in hist)+'] '+str(k)+'=true:='+proof])
    return name
roots=[]
for a,b,c,d in [(1,1,0,1),(1,0,1,1)]:
    for w in [(a,a+b,c,c+d),(a+b,b,c+d,d)]:roots.append(emit(w,(),34))
old=Path('FareyChordBudget.lean').read_text()
start=old.index('def identityCell')
end=old.index('theorem leaves_chord_band')
out+=['def identityCell:Cell:=⟨1,0,0,1⟩', 'theorem checked_four_cones:cones identityCell 34 2=true:=by',
       '  simp only [cones,Bool.and_eq_true]','  exact ⟨⟨'+roots[0]+','+roots[1]+'⟩,⟨'+roots[2]+','+roots[3]+'⟩⟩',old[end:]]
Path('FareyChordBudget.lean').write_text('\n'.join(out)+'\n')
print(len(labels),'subtree checks',sum(map(len,out)))
