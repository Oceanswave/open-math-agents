import MaskBasis11057x0
import MaskBasis11057x1
import MaskBasis11057x2
import MaskBasis11057x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[860343461513,491454940680,780107653102,571690749091]
private def r11057 : RootData:=⟨11057,860343461513⟩
private theorem cov11057 : Covers (11057^3) r11057.rs := r11057.cover (by unfold RootData.ok r11057; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11057^3) rs := by
  rw [show rs=r11057.rs by decide +kernel]
  exact cov11057
theorem value11057 : SquareGoal 11057 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1162668) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11057x0
  · exact clear11057x1
  · exact clear11057x2
  · exact clear11057x3
#print axioms value11057
end PowerfulEuclid.Cube.Primitive.Masks
