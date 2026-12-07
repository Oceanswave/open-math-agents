import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[228023308018,122513220223855,116725025389646,6016218142227]
private def r49697 : RootData:=⟨49697,228023308018⟩
private theorem cv49697 : Covers (49697^3) r49697.rs := r49697.cover (by unfold RootData.ok r49697; norm_num)
private theorem cover : Covers (49697^3) roots:=by
  rw [show roots=r49697.rs by decide +kernel]
  exact cv49697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49697 11078864 228023308018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49697 11078864 122513220223855=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49697 11078864 116725025389646=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49697 11078864 6016218142227=false := by decide +kernel
theorem low49697 : SquareGoal 49697:=by
  apply via_roots (ps:=mods) (T:=11078864) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
