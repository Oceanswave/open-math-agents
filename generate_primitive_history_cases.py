"""Produce exact first-reversal exclusion certificates from rational 2-adic phases."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from explore_primitive_history import candidates,cylinder
from generate_full_history_cover import cut,options,subtract
from generate_fan_threshold_certificates import find,table
C=Q(49,400)
def integral(row):
    d=lcm(*(Q(x).denominator for x in row))
    return tuple(int(d*x) for x in row)
def certificate(r,e,k):
    a,b,bits=cylinder(r,e,40);z=Q(r*e,2**k);M=Q(r*r,2**k)
    eqs=[(1,0,z),(-1,0,-z),(0,1,M),(0,-1,-M)]
    rows=[integral(row) for row in eqs]+table(C,4,False,False,a,b)
    def contradiction(rowset):
        v=find(rowset)
        return None if v is None else '(.lin '+' '.join(map(str,v))+')'
    w=contradiction(rows);L,R=(1,-1,-1),(0,1,1);route=[]
    for i,bit in enumerate(bits[:25]):
        if w:break
        for tag,v,ordered in options(L,R,i+1,2):
            if v[2]>=0 and tag.startswith('.probe '):
                path=tag[7:-1]
                ordered=(0 if not path else len(path.split(',')))<i+1
            pos=cut(C,v,a,b,1)
            if pos[0]*z+pos[1]*M>=pos[2]:continue
            stop=contradiction([pos]+rows)
            if not stop:continue
            neg=cut(C,v,a,b,-1)
            other='.emptyL' if ordered else contradiction([neg]+rows)
            if other:w='('+tag+' '+stop+' '+other+')';break
        if w:break
        if i==24:break
        if bit:
            wrong=subtract(R,L)
            assert max(wrong[0]+wrong[1]*x for x in (a,b))<=0
            L=subtract(L,R);route.append(True)
        else:
            wrong=subtract(L,R)
            assert max(wrong[0]+wrong[1]*x for x in (a,b))<=0
            R=subtract(R,L);route.append(False)
    if not w:raise RuntimeError((r,e,k))
    for bit in reversed(route):
        w='(.advance '+w+' .emptyR)' if bit else '(.advance .emptyL '+w+')'
    return w
def write(B):
    p=Path(__file__).resolve().parent
    hits=sorted(candidates(B))
    lines=['import PrimitiveHistoryCertificates','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan',
           'set_option maxRecDepth 80000','set_option maxHeartbeats 0']
    for r,e,k in hits:
        lines.append(f'private def w{r}e{e}:HistoryStep:='+certificate(r,e,k))
        lines.append(f'theorem checked{r}e{e}:primitiveCheck {r} {e} {k} w{r}e{e}=true:=by decide +kernel')
    lines.append('def phaseSurvivors:List (ℕ×ℕ×ℕ):=['+','.join(f'({r},{e},{k})' for r,e,k in hits)+']')
    lines+=['theorem rejected_phase_survivors {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400))',
        '    (D:HistoryPacket b h s) (S:PrimitiveScale b h s t r k e) (odd:Odd r)',
        '    (hit:(r,e,k)∈phaseSurvivors):False:=by',
        '  simp only [phaseSurvivors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit',
        '  rcases hit with '+'|'.join('⟨rfl,rfl,rfl⟩' for _ in hits)]
    for r,e,k in hits:lines.append(f'  · exact rejected_history fl D S odd _ checked{r}e{e}')
    lines+=['#print axioms rejected_phase_survivors','end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    (p/f'PrimitiveCases{B}.lean').write_text('\n'.join(lines)+'\n')
    print(B,len(hits),sum(map(len,lines)))
if __name__=='__main__':
    import sys
    write(int(sys.argv[1]))
