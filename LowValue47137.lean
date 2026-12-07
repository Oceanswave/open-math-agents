import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[65492850876712,39240697123641,76673239604669,28060308395684]
private def r47137 : RootData:=⟨47137,65492850876712⟩
private theorem cv47137 : Covers (47137^3) r47137.rs := r47137.cover (by unfold RootData.ok r47137; norm_num)
private theorem cover : Covers (47137^3) roots:=by
  rw [show roots=r47137.rs by decide +kernel]
  exact cv47137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47137 10233940 65492850876712=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47137 10233940 39240697123641=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47137 10233940 76673239604669=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47137 10233940 28060308395684=false := by decide +kernel
theorem low47137 : SquareGoal 47137:=by
  apply via_roots (ps:=mods) (T:=10233940) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
