import MaskBasis10177x0
import MaskBasis10177x1
import MaskBasis10177x2
import MaskBasis10177x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[341577356866,712468058367,477898599512,576146815721]
private def r10177 : RootData:=⟨10177,341577356866⟩
private theorem cov10177 : Covers (10177^3) r10177.rs := r10177.cover (by unfold RootData.ok r10177; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10177^3) rs := by
  rw [show rs=r10177.rs by decide +kernel]
  exact cov10177
theorem value10177 : SquareGoal 10177 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1026667) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10177x0
  · exact clear10177x1
  · exact clear10177x2
  · exact clear10177x3
#print axioms value10177
end PowerfulEuclid.Cube.Primitive.Masks
