import MaskBasis10321x0
import MaskBasis10321x1
import MaskBasis10321x2
import MaskBasis10321x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[833539251179,265885054982,840674183430,258750122731]
private def r10321 : RootData:=⟨10321,833539251179⟩
private theorem cov10321 : Covers (10321^3) r10321.rs := r10321.cover (by unfold RootData.ok r10321; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10321^3) rs := by
  rw [show rs=r10321.rs by decide +kernel]
  exact cov10321
theorem value10321 : SquareGoal 10321 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1048534) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10321x0
  · exact clear10321x1
  · exact clear10321x2
  · exact clear10321x3
#print axioms value10321
end PowerfulEuclid.Cube.Primitive.Masks
