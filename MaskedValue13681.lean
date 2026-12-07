import MaskBasis13681x0
import MaskBasis13681x1
import MaskBasis13681x2
import MaskBasis13681x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2461592716536,99076783705,423623969200,2137045531041]
private def r13681 : RootData:=⟨13681,2461592716536⟩
private theorem cov13681 : Covers (13681^3) r13681.rs := r13681.cover (by unfold RootData.ok r13681; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13681^3) rs := by
  rw [show rs=r13681.rs by decide +kernel]
  exact cov13681
theorem value13681 : SquareGoal 13681 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1600209) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13681x0
  · exact clear13681x1
  · exact clear13681x2
  · exact clear13681x3
#print axioms value13681
end PowerfulEuclid.Cube.Primitive.Masks
