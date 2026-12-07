import MaskBasis13729x0
import MaskBasis13729x1
import MaskBasis13729x2
import MaskBasis13729x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[935699288133,1652017331356,546971423979,2040745195510]
private def r13729 : RootData:=⟨13729,935699288133⟩
private theorem cov13729 : Covers (13729^3) r13729.rs := r13729.cover (by unfold RootData.ok r13729; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13729^3) rs := by
  rw [show rs=r13729.rs by decide +kernel]
  exact cov13729
theorem value13729 : SquareGoal 13729 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1608638) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13729x0
  · exact clear13729x1
  · exact clear13729x2
  · exact clear13729x3
#print axioms value13729
end PowerfulEuclid.Cube.Primitive.Masks
