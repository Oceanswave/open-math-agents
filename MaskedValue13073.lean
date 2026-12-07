import MaskBasis13073x0
import MaskBasis13073x1
import MaskBasis13073x2
import MaskBasis13073x3
import MaskBasis13073x4
import MaskBasis13073x5
import MaskBasis13073x6
import MaskBasis13073x7
import MaskBasis13073x8
import MaskBasis13073x9
import MaskBasis13073x10
import MaskBasis13073x11
import MaskBasis13073x12
import MaskBasis13073x13
import MaskBasis13073x14
import MaskBasis13073x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1372634064072,925251081205,1447051668112,850833477165,1308968138812,861585155945,1383385742852,787167551905,1971093761516,1523710778649,2045511365556,1449293174609,710508441368,263125458501,784926045408,188707854461]
private def r17 : RootData:=⟨17,4514⟩
private theorem cov17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r769 : RootData:=⟨769,178618110⟩
private theorem cov769 : Covers (769^3) r769.rs := r769.cover (by unfold RootData.ok r769; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13073^3) rs := by
  rw [show rs=compose (17^3) (769^3) r17.rs r769.rs by decide +kernel,show 13073^3=17^3*769^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov17 cov769
theorem value13073 : SquareGoal 13073 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1494730) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear13073x0
  · exact clear13073x1
  · exact clear13073x2
  · exact clear13073x3
  · exact clear13073x4
  · exact clear13073x5
  · exact clear13073x6
  · exact clear13073x7
  · exact clear13073x8
  · exact clear13073x9
  · exact clear13073x10
  · exact clear13073x11
  · exact clear13073x12
  · exact clear13073x13
  · exact clear13073x14
  · exact clear13073x15
#print axioms value13073
end PowerfulEuclid.Cube.Primitive.Masks
