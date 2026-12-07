import MaskBasis14321x0
import MaskBasis14321x1
import MaskBasis14321x2
import MaskBasis14321x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1372518035816,1564590762345,1613615376392,1323493421769]
private def r14321 : RootData:=⟨14321,1372518035816⟩
private theorem cov14321 : Covers (14321^3) r14321.rs := r14321.cover (by unfold RootData.ok r14321; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (14321^3) rs := by
  rw [show rs=r14321.rs by decide +kernel]
  exact cov14321
theorem value14321 : SquareGoal 14321 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1713799) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear14321x0
  · exact clear14321x1
  · exact clear14321x2
  · exact clear14321x3
#print axioms value14321
end PowerfulEuclid.Cube.Primitive.Masks
