import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[39829748355959,74911913627898,69535460579174,45206201404683]
private def r48593 : RootData:=⟨48593,39829748355959⟩
private theorem cv48593 : Covers (48593^3) r48593.rs := r48593.cover (by unfold RootData.ok r48593; norm_num)
private theorem cover : Covers (48593^3) roots:=by
  rw [show roots=r48593.rs by decide +kernel]
  exact cv48593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48593 10711753 39829748355959=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48593 10711753 74911913627898=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48593 10711753 69535460579174=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48593 10711753 45206201404683=false := by decide +kernel
theorem low48593 : SquareGoal 48593:=by
  apply via_roots (ps:=mods) (T:=10711753) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
