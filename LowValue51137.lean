import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[107255880539227,26467004689126,99976856855877,33746028372476]
private def r51137 : RootData:=⟨51137,107255880539227⟩
private theorem cv51137 : Covers (51137^3) r51137.rs := r51137.cover (by unfold RootData.ok r51137; norm_num)
private theorem cover : Covers (51137^3) roots:=by
  rw [show roots=r51137.rs by decide +kernel]
  exact cv51137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51137 11563861 107255880539227=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51137 11563861 26467004689126=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51137 11563861 99976856855877=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51137 11563861 33746028372476=false := by decide +kernel
theorem low51137 : SquareGoal 51137:=by
  apply via_roots (ps:=mods) (T:=11563861) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
