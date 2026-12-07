import QuadraticImageRational
namespace MinkowskiSeparation.Quadratic
open Set OMA.S_oeis_a048820
theorem degree_two_fixed_points {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (fixed:f x=x) {a b c:ℤ} (lead:a≠0)
    (root:(a:ℝ)*x^2+(b:ℝ)*x+c=0) : x=0 ∨ x=1/2 ∨ x=1:=by
  by_contra! different
  rcases lt_or_gt_of_ne different.2.1 with left|right
  · exact no_quadratic_lower_fixed hf ⟨lt_of_le_of_ne hx.1 different.1.symm,left⟩ fixed a b c lead root
  · have yz:1-x∈Ioo (0:ℝ) (1/2):=⟨by linarith [lt_of_le_of_ne hx.2 different.2.2],by linarith⟩
    have fy : f (1-x)=1-x:=by rw [hf.2.2.2.1 x hx,fixed]
    apply no_quadratic_lower_fixed hf yz fy a (-2*a-b) (a+b+c) lead
    push_cast
    linear_combination root
#print axioms degree_two_fixed_points
end MinkowskiSeparation.Quadratic
