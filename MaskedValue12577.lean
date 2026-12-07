import MaskBasis12577x0
import MaskBasis12577x1
import MaskBasis12577x2
import MaskBasis12577x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[615555756314,1373885787719,1057475713518,931965830515]
private def r12577 : RootData:=⟨12577,615555756314⟩
private theorem cov12577 : Covers (12577^3) r12577.rs := r12577.cover (by unfold RootData.ok r12577; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12577^3) rs := by
  rw [show rs=r12577.rs by decide +kernel]
  exact cov12577
theorem value12577 : SquareGoal 12577 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1410475) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12577x0
  · exact clear12577x1
  · exact clear12577x2
  · exact clear12577x3
#print axioms value12577
end PowerfulEuclid.Cube.Primitive.Masks
