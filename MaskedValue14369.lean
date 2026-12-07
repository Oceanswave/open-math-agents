import MaskBasis14369x0
import MaskBasis14369x1
import MaskBasis14369x2
import MaskBasis14369x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1492837664257,1473903341152,1829974396396,1136766609013]
private def r14369 : RootData:=⟨14369,1492837664257⟩
private theorem cov14369 : Covers (14369^3) r14369.rs := r14369.cover (by unfold RootData.ok r14369; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14369^3) rs := by
  rw [show rs=r14369.rs by decide +kernel]
  exact cov14369
theorem value14369 : SquareGoal 14369 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1722423) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14369x0
  · exact clear14369x1
  · exact clear14369x2
  · exact clear14369x3
#print axioms value14369
end PowerfulEuclid.Cube.Primitive.Masks
