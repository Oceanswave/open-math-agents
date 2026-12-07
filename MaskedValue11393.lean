import MaskBasis11393x0
import MaskBasis11393x1
import MaskBasis11393x2
import MaskBasis11393x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[926536823020,552279692437,493556307132,985260208325]
private def r11393 : RootData:=⟨11393,926536823020⟩
private theorem cov11393 : Covers (11393^3) r11393.rs := r11393.cover (by unfold RootData.ok r11393; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11393^3) rs := by
  rw [show rs=r11393.rs by decide +kernel]
  exact cov11393
theorem value11393 : SquareGoal 11393 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1216065) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear11393x0
  · exact clear11393x1
  · exact clear11393x2
  · exact clear11393x3
#print axioms value11393
end PowerfulEuclid.Cube.Primitive.Masks
