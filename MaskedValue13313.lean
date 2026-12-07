import MaskBasis13313x0
import MaskBasis13313x1
import MaskBasis13313x2
import MaskBasis13313x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[22521031096,2337021424201,1089478916360,1270063538937]
private def r13313 : RootData:=⟨13313,22521031096⟩
private theorem cov13313 : Covers (13313^3) r13313.rs := r13313.cover (by unfold RootData.ok r13313; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13313^3) rs := by
  rw [show rs=r13313.rs by decide +kernel]
  exact cov13313
theorem value13313 : SquareGoal 13313 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1536080) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13313x0
  · exact clear13313x1
  · exact clear13313x2
  · exact clear13313x3
#print axioms value13313
end PowerfulEuclid.Cube.Primitive.Masks
