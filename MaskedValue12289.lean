import MaskBasis12289x0
import MaskBasis12289x1
import MaskBasis12289x2
import MaskBasis12289x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1033022982822,822855910747,15199200103,1840679693466]
private def r12289 : RootData:=⟨12289,1033022982822⟩
private theorem cov12289 : Covers (12289^3) r12289.rs := r12289.cover (by unfold RootData.ok r12289; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12289^3) rs := by
  rw [show rs=r12289.rs by decide +kernel]
  exact cov12289
theorem value12289 : SquareGoal 12289 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1362306) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12289x0
  · exact clear12289x1
  · exact clear12289x2
  · exact clear12289x3
#print axioms value12289
end PowerfulEuclid.Cube.Primitive.Masks
