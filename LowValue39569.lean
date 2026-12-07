import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20913063688451,41040347568558,60611392620438,1342018636571]
private def r39569 : RootData:=⟨39569,20913063688451⟩
private theorem cv39569 : Covers (39569^3) r39569.rs := r39569.cover (by unfold RootData.ok r39569; norm_num)
private theorem cover : Covers (39569^3) roots:=by
  rw [show roots=r39569.rs by decide +kernel]
  exact cv39569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39569 7871048 20913063688451=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39569 7871048 41040347568558=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39569 7871048 60611392620438=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39569 7871048 1342018636571=false := by decide +kernel
theorem low39569 : SquareGoal 39569:=by
  apply via_roots (ps:=mods) (T:=7871048) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
