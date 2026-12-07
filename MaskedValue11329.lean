import MaskBasis11329x0
import MaskBasis11329x1
import MaskBasis11329x2
import MaskBasis11329x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[352894428880,1101140135409,965112412135,488922152154]
private def r11329 : RootData:=⟨11329,352894428880⟩
private theorem cov11329 : Covers (11329^3) r11329.rs := r11329.cover (by unfold RootData.ok r11329; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11329^3) rs := by
  rw [show rs=r11329.rs by decide +kernel]
  exact cov11329
theorem value11329 : SquareGoal 11329 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1205833) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11329x0
  · exact clear11329x1
  · exact clear11329x2
  · exact clear11329x3
#print axioms value11329
end PowerfulEuclid.Cube.Primitive.Masks
