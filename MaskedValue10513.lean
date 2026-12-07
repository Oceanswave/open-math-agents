import MaskBasis10513x0
import MaskBasis10513x1
import MaskBasis10513x2
import MaskBasis10513x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[140547607926,1021382467771,186197393719,975732681978]
private def r10513 : RootData:=⟨10513,140547607926⟩
private theorem cov10513 : Covers (10513^3) r10513.rs := r10513.cover (by unfold RootData.ok r10513; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10513^3) rs := by
  rw [show rs=r10513.rs by decide +kernel]
  exact cov10513
theorem value10513 : SquareGoal 10513 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1077928) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10513x0
  · exact clear10513x1
  · exact clear10513x2
  · exact clear10513x3
#print axioms value10513
end PowerfulEuclid.Cube.Primitive.Masks
