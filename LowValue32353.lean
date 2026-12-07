import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10545394763197,23319027687780,33534606004035,329816446942]
private def r32353 : RootData:=⟨32353,10545394763197⟩
private theorem cv32353 : Covers (32353^3) r32353.rs := r32353.cover (by unfold RootData.ok r32353; norm_num)
private theorem cover : Covers (32353^3) roots:=by
  rw [show roots=r32353.rs by decide +kernel]
  exact cv32353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32353 5819314 10545394763197=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32353 5819314 23319027687780=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32353 5819314 33534606004035=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32353 5819314 329816446942=false := by decide +kernel
theorem low32353 : SquareGoal 32353:=by
  apply via_roots (ps:=mods) (T:=5819314) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
