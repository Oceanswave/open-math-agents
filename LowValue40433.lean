import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[48575751397956,17525228464781,65832088142823,268891719914]
private def r40433 : RootData:=⟨40433,48575751397956⟩
private theorem cv40433 : Covers (40433^3) r40433.rs := r40433.cover (by unfold RootData.ok r40433; norm_num)
private theorem cover : Covers (40433^3) roots:=by
  rw [show roots=r40433.rs by decide +kernel]
  exact cv40433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40433 8130250 48575751397956=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40433 8130250 17525228464781=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40433 8130250 65832088142823=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40433 8130250 268891719914=false := by decide +kernel
theorem low40433 : SquareGoal 40433:=by
  apply via_roots (ps:=mods) (T:=8130250) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
