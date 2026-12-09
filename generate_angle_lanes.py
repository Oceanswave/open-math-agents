"""Certify all angle intervals outside the narrow surviving window by earlier Farey vertices."""
from fractions import Fraction as F
from pathlib import Path
import json
from generate_full_history_cover import options,cut,subtract
from generate_primitive_history_cases import integral
from generate_fan_threshold_certificates import find

C=F(49,400)
ROWS=list(map(integral,[(1,0,C),(-1,0,-F(1,8)),(0,1,F(121,100)),(0,-1,-F(63,50))]))
lo,hi=F(13971,16384),F(6993,8192)
lower,upper=F(2085425337960,2443227759287),F(1811052223353,2121779660519)
def rat(x):return f'({x.numerator}/{x.denominator})'
def strip(c):
    A,B,D=c
    return A*(F(1,8) if A>=0 else C)+B*(F(63,50) if B>=0 else F(121,100))<D
def segments():
    out=[]
    def visit(L,R,a,b,route,history):
        if lower<=a<=b<=upper:
            out.append((a,b,'.retain'));return
        depth=len(route)
        unit=tuple((tag,v,ordered,depth,sum(bit<<i for i,bit in enumerate(route))) for tag,v,ordered in options(L,R,depth+1,2))
        history=history+[unit]
        for group in reversed(history):
            for tag,v,ordered,n,code in group:
                pos=cut(C,v,a,b,1)
                if not strip(pos):continue
                neg=None if ordered else cut(C,v,a,b,-1)
                if neg is not None and not strip(neg):continue
                def leaf(row):
                    i,j,k=find([row,*ROWS]);return f'(.lin {i} {j} {k})'
                witness=f'({tag} {leaf(pos)} {leaf(neg) if neg is not None else ".emptyL"})'
                out.append((a,b,f'(.exclude (rewindRoute {n} {code} {witness}))'));return
        if depth>=82:raise ValueError((a,b,route))
        m=F(R[0]-L[0],L[1]-R[1])
        if a<m:visit(subtract(L,R),R,a,min(m,b),route+[1],history)
        if m<b:visit(L,subtract(R,L),max(m,a),b,route+[0],history)
    visit((1,-1,-1),(0,1,1),lo,hi,[],[])
    assert out[0][0]==lo and out[-1][1]==hi and all(q[1]==r[0] for q,r in zip(out,out[1:]))
    return out

def generate():
    out=segments();root=Path(__file__).resolve().parent
    proof='(fl:floorBound (49/400)) (D:HistoryPacket b h s)'
    ret='(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ)'
    ns='MinkowskiSeparation.MixedGrowth.Chords.BirthFan'
    common=f'namespace {ns}\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\n'
    end=f'end {ns}\n'
    (root/'AngularLocusBounds.lean').write_text('import AngularHistoryLanes\n'+common+f'def locusLower:ℚ:={rat(lower)}\ndef locusUpper:ℚ:={rat(upper)}\n'+end)
    chunks=[out[i:i+16] for i in range(0,len(out),16)]
    def module(i):return 'AngularLocusSegment'+str(i)
    for i,chunk in enumerate(chunks):
        text='import AngularLocusBounds\n'+common+'private def tiles:List (ℚ×AngleTile):=[\n  '+',\n  '.join(f'({rat(v)},{w})' for _,v,w in chunk)+']\n'
        a,b=map(rat,(chunk[0][0],chunk[-1][1]))
        text+=f'private theorem run:chainCheck locusLower locusUpper tiles {a} {b}=true:=by decide +kernel\n'
        text+=f'theorem locusSegment{i} {{b h:ℕ}} {{s:Bool}} {proof} (L:({a}:ℝ) ≤ θ b h s) (R:θ b h s ≤ ({b}:ℝ)):{ret}:=by\n  apply chain_localizes fl D tiles {a} {b} (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run\n'
        (root/(module(i)+'.lean')).write_text(text+end)
    text=''.join('import '+module(i)+'\n' for i in range(len(chunks)))+common+f'theorem confined_history_angle {{b h:ℕ}} {{s:Bool}} {proof}:{ret}:=by\n'
    text+='  have L:=D.packet.box.angleLow\n  have R:=D.packet.box.angleHigh\n'
    for i,chunk in enumerate(chunks):
        if i+1==len(chunks):text+=f'  exact locusSegment{i} fl D L R\n';break
        m=rat(chunk[-1][1])
        text+=f'  by_cases cut:θ b h s ≤ ({m}:ℝ)\n  · exact locusSegment{i} fl D L cut\n  have L:=le_of_not_ge cut\n  clear cut\n'
    (root/'ConfinedHistoryAngle.lean').write_text(text+'#print axioms confined_history_angle\n'+end)
    meta={'intervals':len(out),'retained':sum(w=='.retain' for _,_,w in out),'modules':['AngularLocusBounds']+[module(i) for i in range(len(chunks))]+['ConfinedHistoryAngle'],'low':str(lower),'upper':str(upper)}
    (root/'angular-locus-segments.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(meta,flush=True)
if __name__=='__main__':generate()
