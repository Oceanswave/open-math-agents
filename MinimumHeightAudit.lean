import FixedContactExcluded
import CubeFreeInitialAddress
import LeastDyadicDenominator
namespace MinkowskiSeparation.MixedGrowth
open Set OMA.S_oeis_a048820 Bisection Chords

theorem initial_cube_forces_nine {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) {h t:ℕ} (hp:0<h) (fit:t<2^h)
    (rep:address x (3*h)=repeatedIndex (2^h) t 0 3):hasNine f:=by
  obtain ⟨l,u,wl,wu,fl,fu,left,right,bounds⟩:=extremal_outer hf
  have le_:l≤x:=(bounds x ⟨win.1.le,win.2.le⟩ fx).1
  have ne:l≠x:=by
    rintro rfl
    exact initial_cube_excluded hf win fx (Or.inl left) hp fit rep
  exact two_lower_force_nine hf ⟨l,wl,x,win,lt_of_le_of_ne le_ ne,fl,fx⟩
#print axioms minimal_shadow
#print axioms least_mediant_certificate
#print axioms mediant_reaches_cell
#print axioms periodic_extremal_prefix
#print axioms initial_cube_excluded
#print axioms initial_cube_forces_nine
end MinkowskiSeparation.MixedGrowth

