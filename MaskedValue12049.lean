import MaskBasis12049x0
import MaskBasis12049x1
import MaskBasis12049x2
import MaskBasis12049x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[539569394459,1209685159190,1228815634789,520438918860]
private def r12049 : RootData:=⟨12049,539569394459⟩
private theorem cov12049 : Covers (12049^3) r12049.rs := r12049.cover (by unfold RootData.ok r12049; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12049^3) rs := by
  rw [show rs=r12049.rs by decide +kernel]
  exact cov12049
theorem value12049 : SquareGoal 12049 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1322593) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12049x0
  · exact clear12049x1
  · exact clear12049x2
  · exact clear12049x3
#print axioms value12049
end PowerfulEuclid.Cube.Primitive.Masks
