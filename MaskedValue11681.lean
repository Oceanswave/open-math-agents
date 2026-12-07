import MaskBasis11681x0
import MaskBasis11681x1
import MaskBasis11681x2
import MaskBasis11681x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1079092688386,514730245855,1424470645384,169352288857]
private def r11681 : RootData:=⟨11681,1079092688386⟩
private theorem cov11681 : Covers (11681^3) r11681.rs := r11681.cover (by unfold RootData.ok r11681; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11681^3) rs := by
  rw [show rs=r11681.rs by decide +kernel]
  exact cov11681
theorem value11681 : SquareGoal 11681 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1262467) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11681x0
  · exact clear11681x1
  · exact clear11681x2
  · exact clear11681x3
#print axioms value11681
end PowerfulEuclid.Cube.Primitive.Masks
