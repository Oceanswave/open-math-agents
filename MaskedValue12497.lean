import MaskBasis12497x0
import MaskBasis12497x1
import MaskBasis12497x2
import MaskBasis12497x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1176227323329,775491764144,1080167468722,871551618751]
private def r12497 : RootData:=⟨12497,1176227323329⟩
private theorem cov12497 : Covers (12497^3) r12497.rs := r12497.cover (by unfold RootData.ok r12497; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12497^3) rs := by
  rw [show rs=r12497.rs by decide +kernel]
  exact cov12497
theorem value12497 : SquareGoal 12497 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1397039) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12497x0
  · exact clear12497x1
  · exact clear12497x2
  · exact clear12497x3
#print axioms value12497
end PowerfulEuclid.Cube.Primitive.Masks
