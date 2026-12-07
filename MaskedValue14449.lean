import MaskBasis14449x0
import MaskBasis14449x1
import MaskBasis14449x2
import MaskBasis14449x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[673310353075,2343259407774,1440760882356,1575808878493]
private def r14449 : RootData:=⟨14449,673310353075⟩
private theorem cov14449 : Covers (14449^3) r14449.rs := r14449.cover (by unfold RootData.ok r14449; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14449^3) rs := by
  rw [show rs=r14449.rs by decide +kernel]
  exact cov14449
theorem value14449 : SquareGoal 14449 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1736827) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14449x0
  · exact clear14449x1
  · exact clear14449x2
  · exact clear14449x3
#print axioms value14449
end PowerfulEuclid.Cube.Primitive.Masks
