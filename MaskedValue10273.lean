import MaskBasis10273x0
import MaskBasis10273x1
import MaskBasis10273x2
import MaskBasis10273x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[517940011478,566216204939,1046873826784,37282389633]
private def r10273 : RootData:=⟨10273,517940011478⟩
private theorem cov10273 : Covers (10273^3) r10273.rs := r10273.cover (by unfold RootData.ok r10273; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10273^3) rs := by
  rw [show rs=r10273.rs by decide +kernel]
  exact cov10273
theorem value10273 : SquareGoal 10273 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1041228) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10273x0
  · exact clear10273x1
  · exact clear10273x2
  · exact clear10273x3
#print axioms value10273
end PowerfulEuclid.Cube.Primitive.Masks
