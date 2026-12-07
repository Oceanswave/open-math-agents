import MaskBasis10369x0
import MaskBasis10369x1
import MaskBasis10369x2
import MaskBasis10369x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[366960416631,747874656778,753681276184,361153797225]
private def r10369 : RootData:=⟨10369,366960416631⟩
private theorem cov10369 : Covers (10369^3) r10369.rs := r10369.cover (by unfold RootData.ok r10369; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10369^3) rs := by
  rw [show rs=r10369.rs by decide +kernel]
  exact cov10369
theorem value10369 : SquareGoal 10369 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1055857) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10369x0
  · exact clear10369x1
  · exact clear10369x2
  · exact clear10369x3
#print axioms value10369
end PowerfulEuclid.Cube.Primitive.Masks
