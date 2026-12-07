import MaskBasis13553x0
import MaskBasis13553x1
import MaskBasis13553x2
import MaskBasis13553x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2042370258362,447096405015,83770974577,2405695688800]
private def r13553 : RootData:=⟨13553,2042370258362⟩
private theorem cov13553 : Covers (13553^3) r13553.rs := r13553.cover (by unfold RootData.ok r13553; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13553^3) rs := by
  rw [show rs=r13553.rs by decide +kernel]
  exact cov13553
theorem value13553 : SquareGoal 13553 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1577804) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13553x0
  · exact clear13553x1
  · exact clear13553x2
  · exact clear13553x3
#print axioms value13553
end PowerfulEuclid.Cube.Primitive.Masks
