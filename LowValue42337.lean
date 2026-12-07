import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[38147140717682,37738611249071,13846614489973,62039137476780]
private def r42337 : RootData:=⟨42337,38147140717682⟩
private theorem cv42337 : Covers (42337^3) r42337.rs := r42337.cover (by unfold RootData.ok r42337; norm_num)
private theorem cover : Covers (42337^3) roots:=by
  rw [show roots=r42337.rs by decide +kernel]
  exact cv42337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42337 8711242 38147140717682=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42337 8711242 37738611249071=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42337 8711242 13846614489973=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42337 8711242 62039137476780=false := by decide +kernel
theorem low42337 : SquareGoal 42337:=by
  apply via_roots (ps:=mods) (T:=8711242) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
