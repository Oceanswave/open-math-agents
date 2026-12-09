"""Package Abel summation as a project reduction of the central arithmetic series."""
from pathlib import Path
p=Path(__file__).resolve().parent
c=p.parent/'client'
parent='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1'
child=parent+'.H1.R1'
def ns(s):return 'R_'+s.replace('-','_').replace('.','_')
old=(c/'reductions'/(parent+'.lean')).read_text()
arith=old.split('def H1 : Prop := ')[1].split('∀b:ℕ')[0]
body=(p/'OrdinaryDirichletLimit.lean').read_text()
body='\n'.join(l for l in body.splitlines() if not l.startswith(('import ','#print axioms')))
src='import OMAReductions.'+ns(parent)+'\nimport Mathlib\n/-! Reduce ordinary central convergence to sublinear power cancellation in unweighted coefficient sums. Credit: @Oceanswave. -/\n'+'\nnamespace OMA.'+ns(child)+'\nopen Filter Finset Asymptotics\n'
src+='def H1 : Prop := '+arith+'''∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃r:ℝ,0≤r ∧ r<1 ∧
    (fun n:ℕ=>∑k∈Icc 0 n,(jacobiSym (k:ℤ) b:ℂ)*(A k:ℂ)) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)
def H2 : Prop := ∀c:ℕ→ℂ,c 0=0 → ∀r:ℝ,0≤r → r<1 →
    ((fun n:ℕ=>∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)) →
    ∃L:ℂ,Tendsto (fun n:ℕ=>∑k∈range n,c k/(k:ℂ)) atTop (nhds L)
theorem main:H1 → H2 → OMA.'''+ns(parent)+'''.H1:=by
  intro cancel bridge b pos sq res
  obtain ⟨r,hr,lt,growth⟩:=cancel b pos sq res
  obtain ⟨L,lim⟩:=bridge _ (by simp) r hr lt growth
  refine ⟨L,lim.congr (fun n=>sum_congr rfl (fun k _=>?_))⟩
  dsimp only
  rw [mul_div_assoc]
end OMA.'''+ns(child)+'\n'
(c/'reductions'/(child+'.lean')).write_text(src)
proof='import OMAReductions.'+ns(child)+'\nimport Mathlib\n/-! Abel summation for complex coefficient sequences. Credit: @Oceanswave. -/\n'+body+'\ntheorem OMA.solution:OMA.'+ns(child)+'.H2:=by\n  intro c z r hr lt growth\n  exact PowerfulEuclid.CoefficientGrowth.ordinary_at_one z hr lt growth\n'
(c/'proofs'/(child+'.H2.lean')).write_text(proof)
print(child)
