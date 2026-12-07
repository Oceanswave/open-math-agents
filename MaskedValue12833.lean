import MaskBasis12833x0
import MaskBasis12833x1
import MaskBasis12833x2
import MaskBasis12833x3
import MaskBasis12833x4
import MaskBasis12833x5
import MaskBasis12833x6
import MaskBasis12833x7
import MaskBasis12833x8
import MaskBasis12833x9
import MaskBasis12833x10
import MaskBasis12833x11
import MaskBasis12833x12
import MaskBasis12833x13
import MaskBasis12833x14
import MaskBasis12833x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[2078535668143,541268546052,2025548996580,594255217615,1572145467485,34878345394,1519158795922,87865016957,883057385301,1459204276747,830070713738,1512190948310,654209736790,1230356628236,601223065227,1283343299799]
private def r41 : RootData:=⟨41,22629⟩
private theorem cov41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r313 : RootData:=⟨313,17624592⟩
private theorem cov313 : Covers (313^3) r313.rs := r313.cover (by unfold RootData.ok r313; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12833^3) rs := by
  rw [show rs=compose (41^3) (313^3) r41.rs r313.rs by decide +kernel,show 12833^3=41^3*313^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov41 cov313
theorem value12833 : SquareGoal 12833 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1453758) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear12833x0
  · exact clear12833x1
  · exact clear12833x2
  · exact clear12833x3
  · exact clear12833x4
  · exact clear12833x5
  · exact clear12833x6
  · exact clear12833x7
  · exact clear12833x8
  · exact clear12833x9
  · exact clear12833x10
  · exact clear12833x11
  · exact clear12833x12
  · exact clear12833x13
  · exact clear12833x14
  · exact clear12833x15
#print axioms value12833
end PowerfulEuclid.Cube.Primitive.Masks
