import MaskBasis14593x0
import MaskBasis14593x1
import MaskBasis14593x2
import MaskBasis14593x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[4533706545,3103128079312,2897346328235,210315457622]
private def r14593 : RootData:=⟨14593,4533706545⟩
private theorem cov14593 : Covers (14593^3) r14593.rs := r14593.cover (by unfold RootData.ok r14593; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14593^3) rs := by
  rw [show rs=r14593.rs by decide +kernel]
  exact cov14593
theorem value14593 : SquareGoal 14593 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1762856) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14593x0
  · exact clear14593x1
  · exact clear14593x2
  · exact clear14593x3
#print axioms value14593
end PowerfulEuclid.Cube.Primitive.Masks
