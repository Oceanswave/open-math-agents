import MaskBasis13441x0
import MaskBasis13441x1
import MaskBasis13441x2
import MaskBasis13441x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1278177281203,1150080243918,649947981890,1778309543231]
private def r13441 : RootData:=⟨13441,1278177281203⟩
private theorem cov13441 : Covers (13441^3) r13441.rs := r13441.cover (by unfold RootData.ok r13441; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13441^3) rs := by
  rw [show rs=r13441.rs by decide +kernel]
  exact cov13441
theorem value13441 : SquareGoal 13441 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1558286) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13441x0
  · exact clear13441x1
  · exact clear13441x2
  · exact clear13441x3
#print axioms value13441
end PowerfulEuclid.Cube.Primitive.Masks
