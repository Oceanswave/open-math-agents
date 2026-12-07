import MaskBasis10657x0
import MaskBasis10657x1
import MaskBasis10657x2
import MaskBasis10657x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[119480349382,1090852714011,1021012876959,189320186434]
private def r10657 : RootData:=⟨10657,119480349382⟩
private theorem cov10657 : Covers (10657^3) r10657.rs := r10657.cover (by unfold RootData.ok r10657; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10657^3) rs := by
  rw [show rs=r10657.rs by decide +kernel]
  exact cov10657
theorem value10657 : SquareGoal 10657 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1100151) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10657x0
  · exact clear10657x1
  · exact clear10657x2
  · exact clear10657x3
#print axioms value10657
end PowerfulEuclid.Cube.Primitive.Masks
