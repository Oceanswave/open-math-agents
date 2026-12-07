import MaskBasis10193x0
import MaskBasis10193x1
import MaskBasis10193x2
import MaskBasis10193x3
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[562255953618,496768705439,130962271195,928062387862]
private def r10193 : RootData:=⟨10193,562255953618⟩
private theorem cov10193 : Covers (10193^3) r10193.rs := r10193.cover (by unfold RootData.ok r10193; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10193^3) rs := by
  rw [show rs=r10193.rs by decide +kernel]
  exact cov10193
theorem value10193 : SquareGoal 10193 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1029089) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact clear10193x0
  · exact clear10193x1
  · exact clear10193x2
  · exact clear10193x3
#print axioms value10193
end PowerfulEuclid.Cube.Primitive.Masks
