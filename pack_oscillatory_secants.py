"""Package an exact local-secant alternative and the joint obstruction to both clauses."""
from pathlib import Path
import re,collections
p=Path(__file__).resolve().parent
s=(p/'pack_countable_attractor.py').read_text()
exec(s[s.index("c=p.parent"):s.index("count='")].replace("parent+'.H1.R2'","parent+'.H1.R3'"))
steep='∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,(∃q:ℚ,(q:ℝ)=t) ∧ |t-x|<δ ∧ (37/10)*|t-x| < |f t-x|'
floor_='∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,t≠x → |t-x|<δ → 27*|t-x| < 100*|f t-x|'
flat='∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,t≠x ∧ |t-x|<δ ∧ 100*|f t-x|≤27*|t-x|'
cap='∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤2*|t-x|'
red=f"""import {imp(parent)}
import Mathlib
/-! Reduce uniqueness to two tests of the slopes of chords from lower fixed points. Credit: @Oceanswave. -/
namespace {ns(key)}
def H1 : Prop := ∃f:ℝ→ℝ,{mq} f ∧ ∀x∈{seed},f x=x → ({steep}) ∨ ({floor_})
def H2 : Prop := {V}
  ∀f:ℝ→ℝ,{mq} f → ({rev}) → ∃x∈{seed},f x=x ∧ ({flat}) ∧ ({cap})
theorem main:H1 → H2 → {ns(parent)}.H1:=by
  rintro ⟨f,hf,rule⟩ witness rev
  obtain ⟨x,s,fx,F,δ,dp,B⟩:=witness f hf rev
  rcases rule x s fx with H|H
  · obtain ⟨t,U,_,d,g⟩:=H δ dp
    linarith only [g,B t U d,abs_nonneg (t-x)]
  · obtain ⟨e,pos,A⟩:=H
    obtain ⟨t,U,ne,d,g⟩:=F e pos
    exact (not_lt_of_ge g) (A t U ne d)
end {ns(key)}
"""
save('reductions',key,'OscillatoryReduction',red,parent,'NativeContactCensus',ns(key)+'.main')
part=s[s.index('source=(p/'):s.rindex('out+=[row,')]
part=part.replace("visit('CountableFixedSecants')","visit('FixedChordOscillation')").replace("kind='CountableWitness'","kind='OscillatoryWitness'")
exec(part)
out+=[row,'open MinkowskiSeparation.ChordOscillation','theorem OMA.solution : '+ns(key)+'.H2 := by',
      '  intro f hf rev','  change '+rev.replace('V ','UnitRows.V ')+' at rev',
      '  simp only [UnitRows.eq_row] at rev','  obtain ⟨x,s,fx,flat,cap⟩:=reversing_flat_and_bounded hf rev',
      '  obtain ⟨δ,dp,B⟩:=cap (1/100) (by norm_num)',
      '  exact ⟨x,s,fx,flat,δ,dp,by simpa only [show (199/100:ℝ)+1/100=2 by norm_num] using B⟩']
text='\n'.join(out)+'\n'
assert len(text.encode())<524288
save('proofs',key+'.H2','OscillatoryWitness',text,key,'OscillatoryReduction','OMA.solution')
print(len(text.encode()))
