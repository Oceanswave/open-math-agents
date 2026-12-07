import MaskBasis12097x0
import MaskBasis12097x1
import MaskBasis12097x2
import MaskBasis12097x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1696470584683,73773051990,671053935574,1099189701099]
private def r12097 : RootData:=⟨12097,1696470584683⟩
private theorem cov12097 : Covers (12097^3) r12097.rs := r12097.cover (by unfold RootData.ok r12097; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12097^3) rs := by
  rw [show rs=r12097.rs by decide +kernel]
  exact cov12097
theorem value12097 : SquareGoal 12097 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1330505) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12097x0
  · exact clear12097x1
  · exact clear12097x2
  · exact clear12097x3
#print axioms value12097
end PowerfulEuclid.Cube.Primitive.Masks
