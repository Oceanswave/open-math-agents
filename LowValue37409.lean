import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17680316683747,34671082925182,39974594601198,12376805007731]
private def r37409 : RootData:=⟨37409,17680316683747⟩
private theorem cv37409 : Covers (37409^3) r37409.rs := r37409.cover (by unfold RootData.ok r37409; norm_num)
private theorem cover : Covers (37409^3) roots:=by
  rw [show roots=r37409.rs by decide +kernel]
  exact cv37409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37409 7235426 17680316683747=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37409 7235426 34671082925182=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37409 7235426 39974594601198=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37409 7235426 12376805007731=false := by decide +kernel
theorem low37409 : SquareGoal 37409:=by
  apply via_roots (ps:=mods) (T:=7235426) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
