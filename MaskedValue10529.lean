import MaskBasis10529x0
import MaskBasis10529x1
import MaskBasis10529x2
import MaskBasis10529x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[896162503294,271080762595,901141553604,266101712285]
private def r10529 : RootData:=⟨10529,896162503294⟩
private theorem cov10529 : Covers (10529^3) r10529.rs := r10529.cover (by unfold RootData.ok r10529; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10529^3) rs := by
  rw [show rs=r10529.rs by decide +kernel]
  exact cov10529
theorem value10529 : SquareGoal 10529 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1080390) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10529x0
  · exact clear10529x1
  · exact clear10529x2
  · exact clear10529x3
#print axioms value10529
end PowerfulEuclid.Cube.Primitive.Masks
