import MaskBasis13873x0
import MaskBasis13873x1
import MaskBasis13873x2
import MaskBasis13873x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1760602759433,909396610184,224567081317,2445432288300]
private def r13873 : RootData:=⟨13873,1760602759433⟩
private theorem cov13873 : Covers (13873^3) r13873.rs := r13873.cover (by unfold RootData.ok r13873; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13873^3) rs := by
  rw [show rs=r13873.rs by decide +kernel]
  exact cov13873
theorem value13873 : SquareGoal 13873 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1634013) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13873x0
  · exact clear13873x1
  · exact clear13873x2
  · exact clear13873x3
#print axioms value13873
end PowerfulEuclid.Cube.Primitive.Masks
