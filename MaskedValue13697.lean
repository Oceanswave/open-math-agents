import MaskBasis13697x0
import MaskBasis13697x1
import MaskBasis13697x2
import MaskBasis13697x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1413860922649,1155803237224,832021422472,1737642737401]
private def r13697 : RootData:=⟨13697,1413860922649⟩
private theorem cov13697 : Covers (13697^3) r13697.rs := r13697.cover (by unfold RootData.ok r13697; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13697^3) rs := by
  rw [show rs=r13697.rs by decide +kernel]
  exact cov13697
theorem value13697 : SquareGoal 13697 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1603017) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13697x0
  · exact clear13697x1
  · exact clear13697x2
  · exact clear13697x3
#print axioms value13697
end PowerfulEuclid.Cube.Primitive.Masks
