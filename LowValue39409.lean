import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[54034634040990,7170273253939,32280225075930,28924682218999]
private def r39409 : RootData:=⟨39409,54034634040990⟩
private theorem cv39409 : Covers (39409^3) r39409.rs := r39409.cover (by unfold RootData.ok r39409; norm_num)
private theorem cover : Covers (39409^3) roots:=by
  rw [show roots=r39409.rs by decide +kernel]
  exact cv39409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39409 7823356 54034634040990=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39409 7823356 7170273253939=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39409 7823356 32280225075930=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39409 7823356 28924682218999=false := by decide +kernel
theorem low39409 : SquareGoal 39409:=by
  apply via_roots (ps:=mods) (T:=7823356) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
