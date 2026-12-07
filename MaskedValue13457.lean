import MaskBasis13457x0
import MaskBasis13457x1
import MaskBasis13457x2
import MaskBasis13457x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2166929957825,270009597168,736291664145,1700647890848]
private def r13457 : RootData:=⟨13457,2166929957825⟩
private theorem cov13457 : Covers (13457^3) r13457.rs := r13457.cover (by unfold RootData.ok r13457; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13457^3) rs := by
  rw [show rs=r13457.rs by decide +kernel]
  exact cov13457
theorem value13457 : SquareGoal 13457 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1561070) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13457x0
  · exact clear13457x1
  · exact clear13457x2
  · exact clear13457x3
#print axioms value13457
end PowerfulEuclid.Cube.Primitive.Masks
