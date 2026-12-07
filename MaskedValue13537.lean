import MaskBasis13537x0
import MaskBasis13537x1
import MaskBasis13537x2
import MaskBasis13537x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2192973922707,287686322446,1520804374672,959855870481]
private def r13537 : RootData:=⟨13537,2192973922707⟩
private theorem cov13537 : Covers (13537^3) r13537.rs := r13537.cover (by unfold RootData.ok r13537; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13537^3) rs := by
  rw [show rs=r13537.rs by decide +kernel]
  exact cov13537
theorem value13537 : SquareGoal 13537 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1575011) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13537x0
  · exact clear13537x1
  · exact clear13537x2
  · exact clear13537x3
#print axioms value13537
end PowerfulEuclid.Cube.Primitive.Masks
