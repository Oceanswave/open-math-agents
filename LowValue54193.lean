import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[82568240908640,76590164618417,139009289904959,20149115622098]
private def r54193 : RootData:=⟨54193,82568240908640⟩
private theorem cv54193 : Covers (54193^3) r54193.rs := r54193.cover (by unfold RootData.ok r54193; norm_num)
private theorem cover : Covers (54193^3) roots:=by
  rw [show roots=r54193.rs by decide +kernel]
  exact cv54193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54193 12615799 82568240908640=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54193 12615799 76590164618417=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54193 12615799 139009289904959=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54193 12615799 20149115622098=false := by decide +kernel
theorem low54193 : SquareGoal 54193:=by
  apply via_roots (ps:=mods) (T:=12615799) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
