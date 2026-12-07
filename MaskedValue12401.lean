import MaskBasis12401x0
import MaskBasis12401x1
import MaskBasis12401x2
import MaskBasis12401x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[885228838345,1021856478856,174807188790,1732278128411]
private def r12401 : RootData:=⟨12401,885228838345⟩
private theorem cov12401 : Covers (12401^3) r12401.rs := r12401.cover (by unfold RootData.ok r12401; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12401^3) rs := by
  rw [show rs=r12401.rs by decide +kernel]
  exact cov12401
theorem value12401 : SquareGoal 12401 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1380972) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12401x0
  · exact clear12401x1
  · exact clear12401x2
  · exact clear12401x3
#print axioms value12401
end PowerfulEuclid.Cube.Primitive.Masks
