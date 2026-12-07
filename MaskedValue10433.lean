import MaskBasis10433x0
import MaskBasis10433x1
import MaskBasis10433x2
import MaskBasis10433x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[437772878749,697832973988,1090557264459,45048588278]
private def r10433 : RootData:=⟨10433,437772878749⟩
private theorem cov10433 : Covers (10433^3) r10433.rs := r10433.cover (by unfold RootData.ok r10433; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10433^3) rs := by
  rw [show rs=r10433.rs by decide +kernel]
  exact cov10433
theorem value10433 : SquareGoal 10433 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1065648) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10433x0
  · exact clear10433x1
  · exact clear10433x2
  · exact clear10433x3
#print axioms value10433
end PowerfulEuclid.Cube.Primitive.Masks
