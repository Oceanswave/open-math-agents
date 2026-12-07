import MaskBasis10993x0
import MaskBasis10993x1
import MaskBasis10993x2
import MaskBasis10993x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[443088658824,885371957833,1298470514025,29990102632]
private def r10993 : RootData:=⟨10993,443088658824⟩
private theorem cov10993 : Covers (10993^3) r10993.rs := r10993.cover (by unfold RootData.ok r10993; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10993^3) rs := by
  rw [show rs=r10993.rs by decide +kernel]
  exact cov10993
theorem value10993 : SquareGoal 10993 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1152588) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10993x0
  · exact clear10993x1
  · exact clear10993x2
  · exact clear10993x3
#print axioms value10993
end PowerfulEuclid.Cube.Primitive.Masks
