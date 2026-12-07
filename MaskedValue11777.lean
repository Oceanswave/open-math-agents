import MaskBasis11777x0
import MaskBasis11777x1
import MaskBasis11777x2
import MaskBasis11777x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1071421273227,562021881206,741276346979,892166807454]
private def r11777 : RootData:=⟨11777,1071421273227⟩
private theorem cov11777 : Covers (11777^3) r11777.rs := r11777.cover (by unfold RootData.ok r11777; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11777^3) rs := by
  rw [show rs=r11777.rs by decide +kernel]
  exact cov11777
theorem value11777 : SquareGoal 11777 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1278062) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11777x0
  · exact clear11777x1
  · exact clear11777x2
  · exact clear11777x3
#print axioms value11777
end PowerfulEuclid.Cube.Primitive.Masks
