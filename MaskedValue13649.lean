import MaskBasis13649x0
import MaskBasis13649x1
import MaskBasis13649x2
import MaskBasis13649x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[478041896438,2064701302011,1329098695501,1213644502948]
private def r13649 : RootData:=⟨13649,478041896438⟩
private theorem cov13649 : Covers (13649^3) r13649.rs := r13649.cover (by unfold RootData.ok r13649; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13649^3) rs := by
  rw [show rs=r13649.rs by decide +kernel]
  exact cov13649
theorem value13649 : SquareGoal 13649 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1594598) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13649x0
  · exact clear13649x1
  · exact clear13649x2
  · exact clear13649x3
#print axioms value13649
end PowerfulEuclid.Cube.Primitive.Masks
