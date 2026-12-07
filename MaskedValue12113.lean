import MaskBasis12113x0
import MaskBasis12113x1
import MaskBasis12113x2
import MaskBasis12113x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[63466825984,1713810300913,1016233649827,761043477070]
private def r12113 : RootData:=⟨12113,63466825984⟩
private theorem cov12113 : Covers (12113^3) r12113.rs := r12113.cover (by unfold RootData.ok r12113; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12113^3) rs := by
  rw [show rs=r12113.rs by decide +kernel]
  exact cov12113
theorem value12113 : SquareGoal 12113 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1333145) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12113x0
  · exact clear12113x1
  · exact clear12113x2
  · exact clear12113x3
#print axioms value12113
end PowerfulEuclid.Cube.Primitive.Masks
