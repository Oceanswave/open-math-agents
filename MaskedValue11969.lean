import MaskBasis11969x0
import MaskBasis11969x1
import MaskBasis11969x2
import MaskBasis11969x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[264664779867,1449977786342,126787910106,1587854656103]
private def r11969 : RootData:=⟨11969,264664779867⟩
private theorem cov11969 : Covers (11969^3) r11969.rs := r11969.cover (by unfold RootData.ok r11969; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11969^3) rs := by
  rw [show rs=r11969.rs by decide +kernel]
  exact cov11969
theorem value11969 : SquareGoal 11969 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1309443) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11969x0
  · exact clear11969x1
  · exact clear11969x2
  · exact clear11969x3
#print axioms value11969
end PowerfulEuclid.Cube.Primitive.Masks
