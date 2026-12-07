import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[60710704984704,59908980740225,10114194576114,110505491148815]
private def r49409 : RootData:=⟨49409,60710704984704⟩
private theorem cv49409 : Covers (49409^3) r49409.rs := r49409.cover (by unfold RootData.ok r49409; norm_num)
private theorem cover : Covers (49409^3) roots:=by
  rw [show roots=r49409.rs by decide +kernel]
  exact cv49409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49409 10982699 60710704984704=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49409 10982699 59908980740225=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49409 10982699 10114194576114=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49409 10982699 110505491148815=false := by decide +kernel
theorem low49409 : SquareGoal 49409:=by
  apply via_roots (ps:=mods) (T:=10982699) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
