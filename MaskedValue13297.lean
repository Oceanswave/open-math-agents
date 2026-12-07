import MaskBasis13297x0
import MaskBasis13297x1
import MaskBasis13297x2
import MaskBasis13297x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[534681438876,1816363910197,366830639259,1984214709814]
private def r13297 : RootData:=⟨13297,534681438876⟩
private theorem cov13297 : Covers (13297^3) r13297.rs := r13297.cover (by unfold RootData.ok r13297; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (13297^3) rs := by
  rw [show rs=r13297.rs by decide +kernel]
  exact cov13297
theorem value13297 : SquareGoal 13297 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1533311) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear13297x0
  · exact clear13297x1
  · exact clear13297x2
  · exact clear13297x3
#print axioms value13297
end PowerfulEuclid.Cube.Primitive.Masks
