import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[55731241285737,51908356235272,97012120730499,10627476790510]
private def r47569 : RootData:=⟨47569,55731241285737⟩
private theorem cv47569 : Covers (47569^3) r47569.rs := r47569.cover (by unfold RootData.ok r47569; norm_num)
private theorem cover : Covers (47569^3) roots:=by
  rw [show roots=r47569.rs by decide +kernel]
  exact cv47569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47569 10374950 55731241285737=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47569 10374950 51908356235272=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47569 10374950 97012120730499=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47569 10374950 10627476790510=false := by decide +kernel
theorem low47569 : SquareGoal 47569:=by
  apply via_roots (ps:=mods) (T:=10374950) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
