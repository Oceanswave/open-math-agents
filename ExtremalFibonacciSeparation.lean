import ExtremalLogarithmicGap
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open OMA.S_oeis_a048820 Set

def Separated (x:ℝ):Prop:=∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
  1≤((fibonacciAge q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|

theorem extrema_fibonacci_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧ f l=l ∧ f u=u ∧
      Separated l ∧ Separated u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u:=by
  obtain ⟨l,u,hl,hu,fl,fu,_,_,bound⟩:=extremal_exponents hf
  refine ⟨l,u,hl,hu,fl,fu,?_,?_,bound⟩
  · intro p q pp pq cop win
    by_contra! small
    obtain ⟨a,b,ha,al,_,_,fa,_⟩:=fixed_between_other_roots hf fl pp pq cop win small
    exact (not_lt_of_ge (bound a ⟨ha,al.le.trans hl.2.le⟩ fa).1) al
  · intro p q pp pq cop win
    by_contra! small
    obtain ⟨a,b,_,_,ub,hb,_,fb⟩:=fixed_between_other_roots hf fu pp pq cop win small
    exact (not_lt_of_ge (bound b ⟨hu.1.le.trans ub.le,hb⟩ fb).2) ub

#print axioms extrema_fibonacci_separation
#print axioms fibonacci_rational_witness
#print axioms logarithmic_mass_bound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

