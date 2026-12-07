import MaskBasis10001x0
import MaskBasis10001x1
import MaskBasis10001x2
import MaskBasis10001x3
import MaskBasis10001x4
import MaskBasis10001x5
import MaskBasis10001x6
import MaskBasis10001x7
import MaskBasis10001x8
import MaskBasis10001x9
import MaskBasis10001x10
import MaskBasis10001x11
import MaskBasis10001x12
import MaskBasis10001x13
import MaskBasis10001x14
import MaskBasis10001x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[377201478284,937937584390,693652414155,621486648519,62362445611,623098551717,378813381482,306647615846,571585479672,132021555777,888036415543,815870649907,868278474224,428714550329,184429380094,112263614458]
private def r73 : RootData:=⟨73,91625⟩
private theorem cov73 : Covers (73^3) r73.rs := r73.cover (by unfold RootData.ok r73; norm_num)
private def r137 : RootData:=⟨137,1992655⟩
private theorem cov137 : Covers (137^3) r137.rs := r137.cover (by unfold RootData.ok r137; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10001^3) rs := by
  rw [show rs=compose (73^3) (137^3) r73.rs r137.rs by decide +kernel,show 10001^3=73^3*137^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov73 cov137
theorem value10001 : SquareGoal 10001 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1000150) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear10001x0
  · exact clear10001x1
  · exact clear10001x2
  · exact clear10001x3
  · exact clear10001x4
  · exact clear10001x5
  · exact clear10001x6
  · exact clear10001x7
  · exact clear10001x8
  · exact clear10001x9
  · exact clear10001x10
  · exact clear10001x11
  · exact clear10001x12
  · exact clear10001x13
  · exact clear10001x14
  · exact clear10001x15
#print axioms value10001
end PowerfulEuclid.Cube.Primitive.Masks
