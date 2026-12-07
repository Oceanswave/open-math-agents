import MaskBasis11489x0
import MaskBasis11489x1
import MaskBasis11489x2
import MaskBasis11489x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[918063739943,598451183226,406487575557,1110027347612]
private def r11489 : RootData:=⟨11489,918063739943⟩
private theorem cov11489 : Covers (11489^3) r11489.rs := r11489.cover (by unfold RootData.ok r11489; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11489^3) rs := by
  rw [show rs=r11489.rs by decide +kernel]
  exact cov11489
theorem value11489 : SquareGoal 11489 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1231468) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11489x0
  · exact clear11489x1
  · exact clear11489x2
  · exact clear11489x3
#print axioms value11489
end PowerfulEuclid.Cube.Primitive.Masks
