import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11712644256979,22302729120222,13467719246145,20547654131056]
private def r32401 : RootData:=⟨32401,11712644256979⟩
private theorem cv32401 : Covers (32401^3) r32401.rs := r32401.cover (by unfold RootData.ok r32401; norm_num)
private theorem cover : Covers (32401^3) roots:=by
  rw [show roots=r32401.rs by decide +kernel]
  exact cv32401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32401 5832270 11712644256979=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32401 5832270 22302729120222=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32401 5832270 13467719246145=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32401 5832270 20547654131056=false := by decide +kernel
theorem low32401 : SquareGoal 32401:=by
  apply via_roots (ps:=mods) (T:=5832270) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
