import MaskBasis13841x0
import MaskBasis13841x1
import MaskBasis13841x2
import MaskBasis13841x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2016195300936,635370481385,2337957706831,313608075490]
private def r13841 : RootData:=⟨13841,2016195300936⟩
private theorem cov13841 : Covers (13841^3) r13841.rs := r13841.cover (by unfold RootData.ok r13841; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13841^3) rs := by
  rw [show rs=r13841.rs by decide +kernel]
  exact cov13841
theorem value13841 : SquareGoal 13841 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1628362) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13841x0
  · exact clear13841x1
  · exact clear13841x2
  · exact clear13841x3
#print axioms value13841
end PowerfulEuclid.Cube.Primitive.Masks
