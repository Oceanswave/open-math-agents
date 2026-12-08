import FixedExponentDichotomy
open private CapturedTuple.minkRange from CapturedTuple
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem nondyadic_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    (irr:Irrational x):Nondyadic (f x):=by
  intro n j val
  have rat:=Orbit.dyadic_fiber hf unit n j val
  apply irr
  refine ⟨((vertex n j).1:ℚ)/(vertex n j).2,?_⟩
  push_cast
  exact rat.symm

theorem liouville_image_of_approximations {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (irr:Irrational x) (good:¬ExponentAtMostTwo x):
    DyadicLiouville (f x) ∧ Liouville (f x):=by
  have nd:=nondyadic_image hf unit irr
  have range:=CapturedTuple.minkRange hf x unit
  have strict:f x<1:=lt_of_le_of_ne range.2 (by simpa using nd 0 1)
  have h:DyadicLiouville (f x):=by
    by_contra no
    exact good (inverse_exponent hf unit ⟨range.1,strict⟩ nd no)
  exact ⟨h,dyadic_liouville h⟩

#print axioms liouville_image_of_approximations
end MinkowskiSeparation.MixedGrowth

