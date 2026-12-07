import MaskBasis10289x0
import MaskBasis10289x1
import MaskBasis10289x2
import MaskBasis10289x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[300780182131,788449585438,658139207769,431090559800]
private def r10289 : RootData:=⟨10289,300780182131⟩
private theorem cov10289 : Covers (10289^3) r10289.rs := r10289.cover (by unfold RootData.ok r10289; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10289^3) rs := by
  rw [show rs=r10289.rs by decide +kernel]
  exact cov10289
theorem value10289 : SquareGoal 10289 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1043661) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10289x0
  · exact clear10289x1
  · exact clear10289x2
  · exact clear10289x3
#print axioms value10289
end PowerfulEuclid.Cube.Primitive.Masks
