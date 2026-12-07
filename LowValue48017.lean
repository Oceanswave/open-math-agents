import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[71012439686179,39697105934734,6608229158661,104101316462252]
private def r48017 : RootData:=⟨48017,71012439686179⟩
private theorem cv48017 : Covers (48017^3) r48017.rs := r48017.cover (by unfold RootData.ok r48017; norm_num)
private theorem cover : Covers (48017^3) roots:=by
  rw [show roots=r48017.rs by decide +kernel]
  exact cv48017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48017 10521860 71012439686179=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48017 10521860 39697105934734=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48017 10521860 6608229158661=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48017 10521860 104101316462252=false := by decide +kernel
theorem low48017 : SquareGoal 48017:=by
  apply via_roots (ps:=mods) (T:=10521860) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
