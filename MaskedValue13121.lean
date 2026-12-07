import MaskBasis13121x0
import MaskBasis13121x1
import MaskBasis13121x2
import MaskBasis13121x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1185003181165,1073916589396,1760190820107,498728950454]
private def r13121 : RootData:=⟨13121,1185003181165⟩
private theorem cov13121 : Covers (13121^3) r13121.rs := r13121.cover (by unfold RootData.ok r13121; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13121^3) rs := by
  rw [show rs=r13121.rs by decide +kernel]
  exact cov13121
theorem value13121 : SquareGoal 13121 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1502970) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13121x0
  · exact clear13121x1
  · exact clear13121x2
  · exact clear13121x3
#print axioms value13121
end PowerfulEuclid.Cube.Primitive.Masks
