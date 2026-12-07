import MaskBasis10081x0
import MaskBasis10081x1
import MaskBasis10081x2
import MaskBasis10081x3
import MaskBasis10081x4
import MaskBasis10081x5
import MaskBasis10081x6
import MaskBasis10081x7
import MaskBasis10081x8
import MaskBasis10081x9
import MaskBasis10081x10
import MaskBasis10081x11
import MaskBasis10081x12
import MaskBasis10081x13
import MaskBasis10081x14
import MaskBasis10081x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[309203653783,400208115731,151702164266,557709605248,624289245710,715293707658,466787756193,872795197175,215991701704,306996163652,58490212187,464497653169,717501197789,808505659737,559999708272,966007149254]
private def r17 : RootData:=⟨17,4514⟩
private theorem cov17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r593 : RootData:=⟨593,165369709⟩
private theorem cov593 : Covers (593^3) r593.rs := r593.cover (by unfold RootData.ok r593; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10081^3) rs := by
  rw [show rs=compose (17^3) (593^3) r17.rs r593.rs by decide +kernel,show 10081^3=17^3*593^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov17 cov593
theorem value10081 : SquareGoal 10081 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1012174) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear10081x0
  · exact clear10081x1
  · exact clear10081x2
  · exact clear10081x3
  · exact clear10081x4
  · exact clear10081x5
  · exact clear10081x6
  · exact clear10081x7
  · exact clear10081x8
  · exact clear10081x9
  · exact clear10081x10
  · exact clear10081x11
  · exact clear10081x12
  · exact clear10081x13
  · exact clear10081x14
  · exact clear10081x15
#print axioms value10081
end PowerfulEuclid.Cube.Primitive.Masks
