"""Build the finite joint table of character sums and signed ternary counts."""
from math import isqrt
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def ternary(b,w):
    total=0
    for z in range(-isqrt(b//w),isqrt(b//w)+1):
        m=b-w*z*z
        for x in range(-isqrt(m//4),isqrt(m//4)+1):
            y2=m-4*x*x;y=isqrt(y2)
            if y*y==y2:total+=1 if y==0 else 2
    return total
def joint():
    rows=[]
    for b,_,v in json.loads((root/'even-twist-symbols.json').read_text())['twists']:
        a,d=ternary(b,32),ternary(b,8)
        assert 2*v==(2*a-d)**2
        rows.append((b,v,a,d))
    assert len(rows)==251
    return rows
if __name__=='__main__':
    rows=joint()
    s="""import TunnellParameterCensus
import Mathlib.Tactic.Eval
open private OMA.R_mo_191889_R1_H1_R1.grid_digit from OMAReductions.R_mo_191889_R1_H1_R1
namespace PowerfulEuclid.TwistThetaTable
open PowerfulEuclid.CongruentFilter

def row (c L:ℕ):List ℕ:=(List.range (2*L+1)).map (fun i=>c*(i.dist L)^2)
def reps (b c L:ℕ):ℕ:=((row 4 50).flatMap fun a=>(row 1 100).flatMap fun d=>(row c L).map fun z=>a+d+z).count b
def enc (c L:ℕ):ℕ:=((row c L).map (fun i=>2097152^i)).sum
def poly (c L:ℕ):ℕ:=enc 4 50*enc 1 100*enc c L
set_option maxRecDepth 16000 in
theorem reps_digit (b c L:ℕ) (small:101*201*(2*L+1)<2097152):
    reps b c L=poly c L/2097152^b%2097152:=by
  unfold reps poly enc
  apply OMA.R_mo_191889_R1_H1_R1.grid_digit
  simpa only [row,List.length_map,List.length_range] using small
noncomputable def c32:ℕ:=eval% (poly 32 17)
noncomputable def c8:ℕ:=eval% (poly 8 35)
set_option maxRecDepth 32000 in
theorem c32_ok:poly 32 17=c32:=by decide +kernel
set_option maxRecDepth 32000 in
theorem c8_ok:poly 8 35=c8:=by decide +kernel
abbrev Entry:=ℕ×ℤ×ℕ×ℕ
"""
    # Replaying each block uses literal evaluations only after c32_ok and c8_ok.
    groups=[]
    for i in range(0,len(rows),32):
        name='batch'+str(i//32);groups.append(name)
        s+='def '+name+':List Entry:=['+','.join('('+','.join(map(str,row))+')' for row in rows[i:i+32])+']\n'
    s+='def values:List Entry:='+'++'.join(groups)+'\n'
    s+="""
def test (u:Entry):Bool:=
  let b:=u.1;let v:=u.2.1;let a:=u.2.2.1;let d:=u.2.2.2
  decide (c32/2097152^b%2097152=a ∧ c8/2097152^b%2097152=d ∧ 2*v=(2*(a:ℤ)-d)^2)
"""
    s=s.replace('def test (','noncomputable def test (')
    for i,g in enumerate(groups):
        s+=f'set_option maxRecDepth 32000 in\nset_option maxHeartbeats 10000000 in\ntheorem checked{i}:{g}.all test=true:=by decide +kernel\n'
    s+='theorem checked:values.all test=true:=by simp only [values,List.all_append,'+','.join('checked'+str(i) for i in range(len(groups)))+',Bool.and_self]\n'
    s+="""
set_option maxRecDepth 32000 in
theorem inputs:values.map Prod.fst=candidates:=by decide +kernel
theorem exact_counts {b a d:ℕ} {v:ℤ} (entry:(b,v,a,d)∈values):
    reps b 32 17=a ∧ reps b 8 35=d ∧ 2*v=(2*(a:ℤ)-d)^2:=by
  have h:=List.all_eq_true.mp checked (b,v,a,d) entry
  change decide (_ ∧ _ ∧ _)=true at h
  rwa [reps_digit b 32 17 (by decide),reps_digit b 8 35 (by decide),c32_ok,c8_ok]
    <;> exact of_decide_eq_true h
#print axioms inputs
#print axioms exact_counts
end PowerfulEuclid.TwistThetaTable
"""
    s=s.replace('  rwa [reps_digit','  rw [reps_digit').replace('    <;> exact of_decide_eq_true h','  exact of_decide_eq_true h')
    (root/'TwistThetaTable.lean').write_text(s)

