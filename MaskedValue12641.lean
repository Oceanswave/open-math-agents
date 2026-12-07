import MaskBasis12641x0
import MaskBasis12641x1
import MaskBasis12641x2
import MaskBasis12641x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[880119325281,1139847765440,1175421591108,844545499613]
private def r12641 : RootData:=⟨12641,880119325281⟩
private theorem cov12641 : Covers (12641^3) r12641.rs := r12641.cover (by unfold RootData.ok r12641; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12641^3) rs := by
  rw [show rs=r12641.rs by decide +kernel]
  exact cov12641
theorem value12641 : SquareGoal 12641 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1421255) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12641x0
  · exact clear12641x1
  · exact clear12641x2
  · exact clear12641x3
#print axioms value12641
end PowerfulEuclid.Cube.Primitive.Masks
