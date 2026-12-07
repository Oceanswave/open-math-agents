import MaskBasis11441x0
import MaskBasis11441x1
import MaskBasis11441x2
import MaskBasis11441x3
import MaskBasis11441x4
import MaskBasis11441x5
import MaskBasis11441x6
import MaskBasis11441x7
import MaskBasis11441x8
import MaskBasis11441x9
import MaskBasis11441x10
import MaskBasis11441x11
import MaskBasis11441x12
import MaskBasis11441x13
import MaskBasis11441x14
import MaskBasis11441x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[493953648465,343695055851,958056071458,1377179271979,1153891583270,1003632990656,120407367142,539530567663,280883617782,130625025168,744986040775,1164109241296,1366961613953,1216703021339,333477397825,752600598346]
private def r17 : RootData:=⟨17,4514⟩
private theorem cov17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r673 : RootData:=⟨673,143276925⟩
private theorem cov673 : Covers (673^3) r673.rs := r673.cover (by unfold RootData.ok r673; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11441^3) rs := by
  rw [show rs=compose (17^3) (673^3) r17.rs r673.rs by decide +kernel,show 11441^3=17^3*673^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov17 cov673
theorem value11441 : SquareGoal 11441 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1223759) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear11441x0
  · exact clear11441x1
  · exact clear11441x2
  · exact clear11441x3
  · exact clear11441x4
  · exact clear11441x5
  · exact clear11441x6
  · exact clear11441x7
  · exact clear11441x8
  · exact clear11441x9
  · exact clear11441x10
  · exact clear11441x11
  · exact clear11441x12
  · exact clear11441x13
  · exact clear11441x14
  · exact clear11441x15
#print axioms value11441
end PowerfulEuclid.Cube.Primitive.Masks
