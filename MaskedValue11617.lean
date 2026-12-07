import MaskBasis11617x0
import MaskBasis11617x1
import MaskBasis11617x2
import MaskBasis11617x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[489062762132,1078705859981,891849984947,675918637166]
private def r11617 : RootData:=⟨11617,489062762132⟩
private theorem cov11617 : Covers (11617^3) r11617.rs := r11617.cover (by unfold RootData.ok r11617; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11617^3) rs := by
  rw [show rs=r11617.rs by decide +kernel]
  exact cov11617
theorem value11617 : SquareGoal 11617 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1252105) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11617x0
  · exact clear11617x1
  · exact clear11617x2
  · exact clear11617x3
#print axioms value11617
end PowerfulEuclid.Cube.Primitive.Masks
