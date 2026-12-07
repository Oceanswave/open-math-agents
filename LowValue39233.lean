import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[59825142990589,563400471748,27546955975766,32841587486571]
private def r39233 : RootData:=⟨39233,59825142990589⟩
private theorem cv39233 : Covers (39233^3) r39233.rs := r39233.cover (by unfold RootData.ok r39233; norm_num)
private theorem cover : Covers (39233^3) roots:=by
  rw [show roots=r39233.rs by decide +kernel]
  exact cv39233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39233 7771006 59825142990589=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39233 7771006 563400471748=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39233 7771006 27546955975766=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39233 7771006 32841587486571=false := by decide +kernel
theorem low39233 : SquareGoal 39233:=by
  apply via_roots (ps:=mods) (T:=7771006) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
