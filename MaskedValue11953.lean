import MaskBasis11953x0
import MaskBasis11953x1
import MaskBasis11953x2
import MaskBasis11953x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[549996061324,1157779358853,865964576225,841810843952]
private def r11953 : RootData:=⟨11953,549996061324⟩
private theorem cov11953 : Covers (11953^3) r11953.rs := r11953.cover (by unfold RootData.ok r11953; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11953^3) rs := by
  rw [show rs=r11953.rs by decide +kernel]
  exact cov11953
theorem value11953 : SquareGoal 11953 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1306818) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11953x0
  · exact clear11953x1
  · exact clear11953x2
  · exact clear11953x3
#print axioms value11953
end PowerfulEuclid.Cube.Primitive.Masks
