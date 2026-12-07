import MaskBasis14561x0
import MaskBasis14561x1
import MaskBasis14561x2
import MaskBasis14561x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2259001006306,828261834175,1080301561118,2006961279363]
private def r14561 : RootData:=⟨14561,2259001006306⟩
private theorem cov14561 : Covers (14561^3) r14561.rs := r14561.cover (by unfold RootData.ok r14561; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14561^3) rs := by
  rw [show rs=r14561.rs by decide +kernel]
  exact cov14561
theorem value14561 : SquareGoal 14561 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1757060) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14561x0
  · exact clear14561x1
  · exact clear14561x2
  · exact clear14561x3
#print axioms value14561
end PowerfulEuclid.Cube.Primitive.Masks
