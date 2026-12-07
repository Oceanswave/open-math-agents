import MaskBasis13633x0
import MaskBasis13633x1
import MaskBasis13633x2
import MaskBasis13633x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1062336033996,1471475473141,1017428544757,1516382962380]
private def r13633 : RootData:=⟨13633,1062336033996⟩
private theorem cov13633 : Covers (13633^3) r13633.rs := r13633.cover (by unfold RootData.ok r13633; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13633^3) rs := by
  rw [show rs=r13633.rs by decide +kernel]
  exact cov13633
theorem value13633 : SquareGoal 13633 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1591795) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13633x0
  · exact clear13633x1
  · exact clear13633x2
  · exact clear13633x3
#print axioms value13633
end PowerfulEuclid.Cube.Primitive.Masks
