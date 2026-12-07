import MaskBasis12689x0
import MaskBasis12689x1
import MaskBasis12689x2
import MaskBasis12689x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[534987495106,1508077543663,1670868605830,372196432939]
private def r12689 : RootData:=⟨12689,534987495106⟩
private theorem cov12689 : Covers (12689^3) r12689.rs := r12689.cover (by unfold RootData.ok r12689; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12689^3) rs := by
  rw [show rs=r12689.rs by decide +kernel]
  exact cov12689
theorem value12689 : SquareGoal 12689 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1429358) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear12689x0
  · exact clear12689x1
  · exact clear12689x2
  · exact clear12689x3
#print axioms value12689
end PowerfulEuclid.Cube.Primitive.Masks
