import MaskBasis14177x0
import MaskBasis14177x1
import MaskBasis14177x2
import MaskBasis14177x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[781834272571,2067563090662,2303305931115,546091432118]
private def r14177 : RootData:=⟨14177,781834272571⟩
private theorem cov14177 : Covers (14177^3) r14177.rs := r14177.cover (by unfold RootData.ok r14177; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14177^3) rs := by
  rw [show rs=r14177.rs by decide +kernel]
  exact cov14177
theorem value14177 : SquareGoal 14177 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1688015) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14177x0
  · exact clear14177x1
  · exact clear14177x2
  · exact clear14177x3
#print axioms value14177
end PowerfulEuclid.Cube.Primitive.Masks
