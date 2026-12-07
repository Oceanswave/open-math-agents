import MaskBasis13921x0
import MaskBasis13921x1
import MaskBasis13921x2
import MaskBasis13921x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[33719396479,2664090232482,1542002676439,1155806952522]
private def r13921 : RootData:=⟨13921,33719396479⟩
private theorem cov13921 : Covers (13921^3) r13921.rs := r13921.cover (by unfold RootData.ok r13921; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13921^3) rs := by
  rw [show rs=r13921.rs by decide +kernel]
  exact cov13921
theorem value13921 : SquareGoal 13921 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1642501) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13921x0
  · exact clear13921x1
  · exact clear13921x2
  · exact clear13921x3
#print axioms value13921
end PowerfulEuclid.Cube.Primitive.Masks
