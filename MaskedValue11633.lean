import MaskBasis11633x0
import MaskBasis11633x1
import MaskBasis11633x2
import MaskBasis11633x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1114175825845,460079547292,293960002232,1280295370905]
private def r11633 : RootData:=⟨11633,1114175825845⟩
private theorem cov11633 : Covers (11633^3) r11633.rs := r11633.cover (by unfold RootData.ok r11633; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11633^3) rs := by
  rw [show rs=r11633.rs by decide +kernel]
  exact cov11633
theorem value11633 : SquareGoal 11633 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1254693) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11633x0
  · exact clear11633x1
  · exact clear11633x2
  · exact clear11633x3
#print axioms value11633
end PowerfulEuclid.Cube.Primitive.Masks
