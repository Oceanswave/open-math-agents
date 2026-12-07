import MaskBasis10337x0
import MaskBasis10337x1
import MaskBasis10337x2
import MaskBasis10337x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[288129442022,816415900731,121576307217,982969035536]
private def r10337 : RootData:=⟨10337,288129442022⟩
private theorem cov10337 : Covers (10337^3) r10337.rs := r10337.cover (by unfold RootData.ok r10337; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10337^3) rs := by
  rw [show rs=r10337.rs by decide +kernel]
  exact cov10337
theorem value10337 : SquareGoal 10337 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1050973) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10337x0
  · exact clear10337x1
  · exact clear10337x2
  · exact clear10337x3
#print axioms value10337
end PowerfulEuclid.Cube.Primitive.Masks
