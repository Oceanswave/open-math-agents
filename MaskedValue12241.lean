import MaskBasis12241x0
import MaskBasis12241x1
import MaskBasis12241x2
import MaskBasis12241x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1056597330277,777619583244,812619334230,1021597579291]
private def r12241 : RootData:=⟨12241,1056597330277⟩
private theorem cov12241 : Covers (12241^3) r12241.rs := r12241.cover (by unfold RootData.ok r12241; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12241^3) rs := by
  rw [show rs=r12241.rs by decide +kernel]
  exact cov12241
theorem value12241 : SquareGoal 12241 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1354332) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12241x0
  · exact clear12241x1
  · exact clear12241x2
  · exact clear12241x3
#print axioms value12241
end PowerfulEuclid.Cube.Primitive.Masks
