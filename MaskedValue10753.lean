import MaskBasis10753x0
import MaskBasis10753x1
import MaskBasis10753x2
import MaskBasis10753x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[414474363427,828862864350,617153908018,626183319759]
private def r10753 : RootData:=⟨10753,414474363427⟩
private theorem cov10753 : Covers (10753^3) r10753.rs := r10753.cover (by unfold RootData.ok r10753; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10753^3) rs := by
  rw [show rs=r10753.rs by decide +kernel]
  exact cov10753
theorem value10753 : SquareGoal 10753 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1115050) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10753x0
  · exact clear10753x1
  · exact clear10753x2
  · exact clear10753x3
#print axioms value10753
end PowerfulEuclid.Cube.Primitive.Masks
