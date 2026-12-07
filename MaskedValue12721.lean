import MaskBasis12721x0
import MaskBasis12721x1
import MaskBasis12721x2
import MaskBasis12721x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1671525178584,387035902777,1386369158080,672191923281]
private def r12721 : RootData:=⟨12721,1671525178584⟩
private theorem cov12721 : Covers (12721^3) r12721.rs := r12721.cover (by unfold RootData.ok r12721; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12721^3) rs := by
  rw [show rs=r12721.rs by decide +kernel]
  exact cov12721
theorem value12721 : SquareGoal 12721 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1434768) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12721x0
  · exact clear12721x1
  · exact clear12721x2
  · exact clear12721x3
#print axioms value12721
end PowerfulEuclid.Cube.Primitive.Masks
