import CriticalRunBounds
import FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection Bisection.FanDecision

private theorem seed_bounds {x:ℝ} (hx:x∈Bisection.cell 16 27549):5/12<x ∧ x<3/7:=by
  obtain ⟨l,r⟩:=mem_cell.mp hx
  norm_num [CenterGrowth.Located] at l r
  constructor <;> linarith

theorem noncanonical_sides {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f)
    (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):
    (LeftOuter f y ∨ RightOuter f y) ∧ Inward f y:=by
  obtain ⟨l,u,wl,wu,fl,fu,left_,right_,bound⟩:=extremal_outer hf
  obtain ⟨ay,yb⟩:=seed_bounds (lower_seed hf half fy)
  have xhalf:=unit (seed 0 (hx 0))
  obtain ⟨ly,yu⟩:=bound y ⟨ay.le,yb.le⟩ fy
  obtain ⟨neg,pos⟩:=sign_law_of_fewer_than_nine hf fx hx few
  rcases lt_or_gt_of_ne ne with lt|gt
  · have eq:l=y:=ly.eq_of_not_lt (fun h=>few (nine_of_three hf (by linarith [wl.1]) h lt xhalf.2 fl fy fx))
    exact ⟨Or.inl (eq ▸ left_),x-y,sub_pos.mpr lt,Or.inr (fun t yt tx=>neg t (ay.trans yt) (by linarith))⟩
  · have eq:y=u:=yu.eq_of_not_lt (fun h=>few (nine_of_three hf xhalf.1 gt h (by linarith [wu.2]) fx fy fu))
    exact ⟨Or.inr (eq.symm ▸ right_),y-x,sub_pos.mpr gt,Or.inl (fun t xt ty=>pos t (by linarith) (ty.trans yb))⟩

theorem seven_point_runs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f)
    (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):
    ∃ B:ℕ,0<B ∧ ∀ a:ℕ,Mixed (bit y) a (a+B):=by
  obtain ⟨side,inward⟩:=noncanonical_sides hf fx hx few half fy ne
  exact semistable_bounded_runs hf (seed_bounds (lower_seed hf half fy)) fy side inward

#print axioms noncanonical_sides
#print axioms seven_point_runs
end MinkowskiSeparation.MixedGrowth

