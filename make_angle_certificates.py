"""Turn complete covers and their explicitly retained intervals into Lean statements."""
import json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product

def build(src,name,c):
    entries=json.loads(Path(src).read_text())
    assert len(entries)==32
    lines=['import FirstActualHistory','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan',
           'namespace '+name,'set_option maxRecDepth 64000','set_option maxHeartbeats 90000000',
           f'def C:ℚ:={c.numerator}/{c.denominator}']
    keys=[]
    for e in entries:
        t=e['age'];p=e['opposite'];s=e['future'];k=f'tree{t}{int(p)}{int(s)}'
        lines.append(f"private def {k}:AngularTree:="+e['witness'])
        keys.append((f"{t},{str(p).lower()},{str(s).lower()}",k,e['bands']))
    lines+=['def trees:ℕ→Bool→Bool→AngularTree']+[f'  | {pat}=>{k}' for pat,k,_ in keys]+['  | _,_,_=>.keep','def bands:ℕ→Bool→Bool→AngleBands']
    for pat,_,B in keys:
        if B:lines.append(f"  | {pat}=>[" + ','.join('('+a+','+b+')' for a,b in B)+']')
    lines+=['  | _,_,_=>[]','theorem checked:∀t:Fin 8,∀p s:Bool,(trees (t.val+1) p s).check C (t.val+1) p s (bands (t.val+1) p s) 0 1=true:=by decide +kernel',
      'theorem actual (all_:floorBound C) (rev:reversedRow):∃b h t:ℕ,∃s:Bool,inner b h ∧ edgeAt b h s t ∧ (∀r<b+1+t,orderedRow r) ∧ ∃p q:Bool,inBands (θ b h s) (bands t p q):=by',
      '  obtain ⟨b,h,t,s,w,tp,hit,old,data,hist⟩:=first_actual_history all_ rev (by norm_num [C])',
      '  exact ⟨b,h,t,s,w,hit,old,classify_first_angle (by norm_num [C]) (by norm_num [C]) bands trees checked tp data hist⟩',
      '#print axioms checked','#print axioms actual','end '+name,'end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    for src,name,c in [('angles-ninth-12.json','NinthReversalAngles',Q(1,9)),('angles-three-12.json','ThreeReversalAngles',Q(3,25)),('angles-49-14.json','NarrowReversalAngles',Q(49,400))]:
        Path(name+'.lean').write_text(build(src,name,c))
