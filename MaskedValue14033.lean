import MaskBasis14033x0
import MaskBasis14033x1
import MaskBasis14033x2
import MaskBasis14033x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2184252974957,579196798980,2486281348585,277168425352]
private def r14033 : RootData:=⟨14033,2184252974957⟩
private theorem cov14033 : Covers (14033^3) r14033.rs := r14033.cover (by unfold RootData.ok r14033; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14033^3) rs := by
  rw [show rs=r14033.rs by decide +kernel]
  exact cov14033
theorem value14033 : SquareGoal 14033 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1662362) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14033x0
  · exact clear14033x1
  · exact clear14033x2
  · exact clear14033x3
#print axioms value14033
end PowerfulEuclid.Cube.Primitive.Masks
