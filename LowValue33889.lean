import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11663084458210,27257222916159,1736652702104,37183654672265]
private def r33889 : RootData:=⟨33889,11663084458210⟩
private theorem cv33889 : Covers (33889^3) r33889.rs := r33889.cover (by unfold RootData.ok r33889; norm_num)
private theorem cover : Covers (33889^3) roots:=by
  rw [show roots=r33889.rs by decide +kernel]
  exact cv33889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33889 6238614 11663084458210=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33889 6238614 27257222916159=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33889 6238614 1736652702104=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33889 6238614 37183654672265=false := by decide +kernel
theorem low33889 : SquareGoal 33889:=by
  apply via_roots (ps:=mods) (T:=6238614) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
