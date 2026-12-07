import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[32917653829893,14681640915628,33919221771063,13680072974458]
private def r36241 : RootData:=⟨36241,32917653829893⟩
private theorem cv36241 : Covers (36241^3) r36241.rs := r36241.cover (by unfold RootData.ok r36241; norm_num)
private theorem cover : Covers (36241^3) roots:=by
  rw [show roots=r36241.rs by decide +kernel]
  exact cv36241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36241 6899224 32917653829893=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36241 6899224 14681640915628=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36241 6899224 33919221771063=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36241 6899224 13680072974458=false := by decide +kernel
theorem low36241 : SquareGoal 36241:=by
  apply via_roots (ps:=mods) (T:=6899224) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
