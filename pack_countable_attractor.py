"""Package the countable-crossing witness and its reduction to one fixed-point criterion."""
from pathlib import Path
import re,collections
p=Path(__file__).resolve().parent
c=p.parent/'client'
parent='oeis-a048820.R1.H3.R17.H1.R1'
key=parent+'.H1.R2'
def ns(s):return 'OMA.R_'+s.replace('-','_').replace('.','_')
def imp(s):return ns(s).replace('OMA.R_','OMAReductions.R_')
def save(folder,name,file,text,par,localpar,th):
    (c/folder/(name+'.lean')).write_text(text)
    (p/(file+'.lean')).write_text(text.replace('import '+imp(par),'import '+localpar,1)+'#print axioms '+th+'\n')
raw=(c/'reductions'/(parent+'.lean')).read_text().split('def H1 : Prop := ')[1].split('def H2')[0].strip().splitlines()
V=raw[0];rev=raw[1].strip().removeprefix('¬')
mq='OMA.S_oeis_a048820.IsMinkowskiQuestionMark'
seed='Set.Ioo (5/12:ℝ) (3/7)'
fixed='{x∈'+seed+' | f x=x}'
count='('+fixed+').Countable'
unit_='∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,|t-x|<δ ∧ |t-x| < |f t-x|'
cap='∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤|t-x|'
red=f"""import {imp(parent)}
import Mathlib
/-! Reduce the absence of reversed crossings to the cardinality and local expansion of the lower fixed set. Credit: @Oceanswave. -/
namespace {ns(key)}
def H1 : Prop := ∃f:ℝ→ℝ,{mq} f ∧ {count} ∧ ∀x∈{seed},f x=x → {unit_}
def H2 : Prop := {V}
  ∀f:ℝ→ℝ,{mq} f → {count} → ({rev}) → ∃x∈{seed},f x=x ∧ ({cap})
theorem main:H1 → H2 → {ns(parent)}.H1:=by
  rintro ⟨f,hf,count,expands⟩ witness rev
  obtain ⟨x,win,fx,δ,pos,all_⟩:=witness f hf count rev
  obtain ⟨t,u,close,steep⟩:=expands x win fx δ pos
  exact (not_lt_of_ge (all_ t u close)) steep
end {ns(key)}
"""
save('reductions',key,'CountableAttractorReduction',red,parent,'NativeContactCensus',ns(key)+'.main')
source=(p/'pack_two_slope_witness.py').read_text()
part=source[source.index(' ranges=collections.defaultdict(set)'):source.index(' out+=[row,')]
part=part.replace("visit('SlopeTwoCriterion' if kind=='TwoWitness' else 'CofinalAreaWithoutCrossing')","visit('CountableFixedSecants')").replace('if kind=="Cofinal":','if True:')
kind='CountableWitness'
exec('def sections():\n'+part+' return out\n')
out=sections()
out[1:1]=["namespace MinkowskiSeparation.FareySlopes","end MinkowskiSeparation.FareySlopes","namespace MinkowskiSeparation.Bisection.FanDecision","end MinkowskiSeparation.Bisection.FanDecision"]
row='namespace UnitRows\n'+V.replace('let V','def V')+'''\ntheorem eq_row (n j:ℕ):V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
end UnitRows'''
out+=[row,'open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.MixedGrowth.Chords','theorem OMA.solution : '+ns(key)+'.H2 := by',
      '  intro f hf cnt rev','  change '+rev.replace('V ','UnitRows.V ')+' at rev',
      '  simp only [UnitRows.eq_row] at rev','  obtain ⟨x,s,fx,_,cap⟩:=reverse_countable_stable hf cnt rev',
      '  exact ⟨x,s,fx,cap⟩']
text='\n'.join(out)+'\n'
assert len(text.encode())<524288
save('proofs',key+'.H2','CountableAttractorWitness',text,key,'CountableAttractorReduction','OMA.solution')
print(len(text.encode()))
