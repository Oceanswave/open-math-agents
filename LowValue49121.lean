import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[44861638806361,73661078192200,111535745105678,6986971892883]
private def r49121 : RootData:=⟨49121,44861638806361⟩
private theorem cv49121 : Covers (49121^3) r49121.rs := r49121.cover (by unfold RootData.ok r49121; norm_num)
private theorem cover : Covers (49121^3) roots:=by
  rw [show roots=r49121.rs by decide +kernel]
  exact cv49121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49121 10886813 44861638806361=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49121 10886813 73661078192200=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49121 10886813 111535745105678=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49121 10886813 6986971892883=false := by decide +kernel
theorem low49121 : SquareGoal 49121:=by
  apply via_roots (ps:=mods) (T:=10886813) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
