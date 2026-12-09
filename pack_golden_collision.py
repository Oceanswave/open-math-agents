"""Separate a Diophantine collision from the explicit Fibonacci budget comparison."""
from pathlib import Path
p=Path(__file__).resolve().parent
c=p.parent/'client'
par='oeis-a048820.R1.H3.R16.H1.R2'
red=par+'.H1.R5'
def ns(s):return 'R_'+s.replace('-','_').replace('.','_')
head='import OMAReductions.'+ns(par)+'\nimport Mathlib\n/-! Compare the Fibonacci separation at two fixed points with an explicit logarithmic cost. Credit: @Oceanswave. -/\n'
src=head+'namespace OMA.'+ns(red)+'\nopen OMA.S_oeis_a048820 Set Real\n'
decl=(c/'reductions'/(par+'.lean')).read_text().split('def H1 : Prop := ')[1].split('  let sep')[0]
cost='let K:ℝ:=2/log 2-1/log goldenRatio;let C:=fun q:ℕ=>K*log q+2*(log (K*log q+7)/log 2)+13;'
src+='def H1 : Prop := '+cost+'''∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7),
    f l=l → f u=u → l<u → ∃p q:ℕ,0<p ∧ p<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      (C q*(q:ℝ)^2*|l-(p:ℝ)/q|<1 ∨ C q*(q:ℝ)^2*|u-(p:ℝ)/q|<1)
'''
src+='def H2 : Prop := '+decl+'  '+cost+'∀q:ℕ,0<q → (age q:ℝ)+4≤C q\n'
src+='''theorem main:H1 → H2 → OMA.'''+ns(par)+'''.H1:=by
  intro collision compare f hf l wl u wu fl fu sl su
  have rule (x y:ℝ) (wx:x∈Ioo (5/12:ℝ) (3/7)) (wy:y∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (fy:f y=y) (xy:x<y) := collision f hf x wx y wy fx fy xy
  by_contra neq
  rcases lt_or_gt_of_ne neq with A|B
  · obtain ⟨p,q,pp,pq,cop,win,hit⟩:=rule l u wl wu fl fu A
    rcases hit with h|h
    · exact (not_lt_of_ge ((sl p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
    · exact (not_lt_of_ge ((su p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
  · obtain ⟨p,q,pp,pq,cop,win,hit⟩:=rule u l wu wl fu fl B
    rcases hit with h|h
    · exact (not_lt_of_ge ((su p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
    · exact (not_lt_of_ge ((sl p q pp pq cop win).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (compare q (pp.trans pq)) (sq_nonneg _)) (abs_nonneg _)))) h
end OMA.'''+ns(red)+'\n'
(c/'reductions'/(red+'.lean')).write_text(src)
def between(file,start,end):return (p/(file+'.lean')).read_text().split(start,1)[1].split(end,1)[0]
s='import OMAReductions.'+ns(red)+'\nimport Mathlib\n/-! Prove the explicit logarithmic upper bound for every positive integer denominator. Credit: @Oceanswave. -/\nnamespace GoldenCollision\nopen Real Set\n'
s+='private theorem exists_fib_depth'+between('FibonacciFanBudget','private theorem exists_fib_depth','theorem first_depth_le')
s+='private theorem fib_le_golden'+between('CanonicalGoldenGap','private theorem fib_le_golden','theorem golden_dyadic_gap')
s+='noncomputable def goldenCoefficient'+between('GoldenExtremalLaw','noncomputable def goldenCoefficient','theorem golden_separation').replace('MinkowskiSeparation.MixedGrowth.Chords.BirthFan.exists_fib_depth','exists_fib_depth').replace('MinkowskiSeparation.Bisection.fib_le_golden','fib_le_golden')
s+='end GoldenCollision\ntheorem OMA.solution:OMA.'+ns(red)+'.H2:=fun q pos=>GoldenCollision.golden_age_cost q pos\n'
(c/'proofs'/(red+'.H2.lean')).write_text(s)
print(red)
