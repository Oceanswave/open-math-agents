import MaskBasis14081x0
import MaskBasis14081x1
import MaskBasis14081x2
import MaskBasis14081x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2485301096164,306602997277,2263652018396,528252075045]
private def r14081 : RootData:=⟨14081,2485301096164⟩
private theorem cov14081 : Covers (14081^3) r14081.rs := r14081.cover (by unfold RootData.ok r14081; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14081^3) rs := by
  rw [show rs=r14081.rs by decide +kernel]
  exact cov14081
theorem value14081 : SquareGoal 14081 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1670899) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14081x0
  · exact clear14081x1
  · exact clear14081x2
  · exact clear14081x3
#print axioms value14081
end PowerfulEuclid.Cube.Primitive.Masks
