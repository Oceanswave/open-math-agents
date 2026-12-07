import MaskBasis13249x0
import MaskBasis13249x1
import MaskBasis13249x2
import MaskBasis13249x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[65031686062,2260644791187,484566912263,1841109564986]
private def r13249 : RootData:=⟨13249,65031686062⟩
private theorem cov13249 : Covers (13249^3) r13249.rs := r13249.cover (by unfold RootData.ok r13249; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13249^3) rs := by
  rw [show rs=r13249.rs by decide +kernel]
  exact cov13249
theorem value13249 : SquareGoal 13249 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1525016) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13249x0
  · exact clear13249x1
  · exact clear13249x2
  · exact clear13249x3
#print axioms value13249
end PowerfulEuclid.Cube.Primitive.Masks
