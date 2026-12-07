import MaskBasis14401x0
import MaskBasis14401x1
import MaskBasis14401x2
import MaskBasis14401x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1557943064733,1428663058468,2422053599875,564552523326]
private def r14401 : RootData:=⟨14401,1557943064733⟩
private theorem cov14401 : Covers (14401^3) r14401.rs := r14401.cover (by unfold RootData.ok r14401; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14401^3) rs := by
  rw [show rs=r14401.rs by decide +kernel]
  exact cov14401
theorem value14401 : SquareGoal 14401 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1728180) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14401x0
  · exact clear14401x1
  · exact clear14401x2
  · exact clear14401x3
#print axioms value14401
end PowerfulEuclid.Cube.Primitive.Masks
