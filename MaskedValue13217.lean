import MaskBasis13217x0
import MaskBasis13217x1
import MaskBasis13217x2
import MaskBasis13217x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[533114012074,1775751677239,1888160945786,420704743527]
private def r13217 : RootData:=⟨13217,533114012074⟩
private theorem cov13217 : Covers (13217^3) r13217.rs := r13217.cover (by unfold RootData.ok r13217; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13217^3) rs := by
  rw [show rs=r13217.rs by decide +kernel]
  exact cov13217
theorem value13217 : SquareGoal 13217 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1519495) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13217x0
  · exact clear13217x1
  · exact clear13217x2
  · exact clear13217x3
#print axioms value13217
end PowerfulEuclid.Cube.Primitive.Masks
