import MaskBasis13009x0
import MaskBasis13009x1
import MaskBasis13009x2
import MaskBasis13009x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1439760735490,761805424239,1558733686943,642832472786]
private def r13009 : RootData:=⟨13009,1439760735490⟩
private theorem cov13009 : Covers (13009^3) r13009.rs := r13009.cover (by unfold RootData.ok r13009; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13009^3) rs := by
  rw [show rs=r13009.rs by decide +kernel]
  exact cov13009
theorem value13009 : SquareGoal 13009 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1483767) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13009x0
  · exact clear13009x1
  · exact clear13009x2
  · exact clear13009x3
#print axioms value13009
end PowerfulEuclid.Cube.Primitive.Masks
