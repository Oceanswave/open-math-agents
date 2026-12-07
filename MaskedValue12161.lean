import MaskBasis12161x0
import MaskBasis12161x1
import MaskBasis12161x2
import MaskBasis12161x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1498983566266,299505763015,1391193929611,407295399670]
private def r12161 : RootData:=⟨12161,1498983566266⟩
private theorem cov12161 : Covers (12161^3) r12161.rs := r12161.cover (by unfold RootData.ok r12161; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12161^3) rs := by
  rw [show rs=r12161.rs by decide +kernel]
  exact cov12161
theorem value12161 : SquareGoal 12161 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1341077) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12161x0
  · exact clear12161x1
  · exact clear12161x2
  · exact clear12161x3
#print axioms value12161
end PowerfulEuclid.Cube.Primitive.Masks
