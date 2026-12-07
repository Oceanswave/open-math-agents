import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[52866806594308,10907858381869,28043238776710,35731426199467]
private def r39953 : RootData:=⟨39953,52866806594308⟩
private theorem cv39953 : Covers (39953^3) r39953.rs := r39953.cover (by unfold RootData.ok r39953; norm_num)
private theorem cover : Covers (39953^3) roots:=by
  rw [show roots=r39953.rs by decide +kernel]
  exact cv39953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39953 7985904 52866806594308=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39953 7985904 10907858381869=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39953 7985904 28043238776710=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39953 7985904 35731426199467=false := by decide +kernel
theorem low39953 : SquareGoal 39953:=by
  apply via_roots (ps:=mods) (T:=7985904) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
