import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[70186374729989,65048408754300,82100179364926,53134604119363]
private def r51329 : RootData:=⟨51329,70186374729989⟩
private theorem cv51329 : Covers (51329^3) r51329.rs := r51329.cover (by unfold RootData.ok r51329; norm_num)
private theorem cover : Covers (51329^3) roots:=by
  rw [show roots=r51329.rs by decide +kernel]
  exact cv51329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51329 11629049 70186374729989=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51329 11629049 65048408754300=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51329 11629049 82100179364926=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51329 11629049 53134604119363=false := by decide +kernel
theorem low51329 : SquareGoal 51329:=by
  apply via_roots (ps:=mods) (T:=11629049) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
