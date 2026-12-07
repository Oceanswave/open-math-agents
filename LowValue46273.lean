import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[31675176492733,67404132855684,98481030553610,598278794807]
private def r46273 : RootData:=⟨46273,31675176492733⟩
private theorem cv46273 : Covers (46273^3) r46273.rs := r46273.cover (by unfold RootData.ok r46273; norm_num)
private theorem cover : Covers (46273^3) roots:=by
  rw [show roots=r46273.rs by decide +kernel]
  exact cv46273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46273 9953859 31675176492733=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46273 9953859 67404132855684=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46273 9953859 98481030553610=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46273 9953859 598278794807=false := by decide +kernel
theorem low46273 : SquareGoal 46273:=by
  apply via_roots (ps:=mods) (T:=9953859) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
