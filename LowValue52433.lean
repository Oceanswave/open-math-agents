import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28145391862373,116004433604364,59535550797339,84614274669398]
private def r52433 : RootData:=⟨52433,28145391862373⟩
private theorem cv52433 : Covers (52433^3) r52433.rs := r52433.cover (by unfold RootData.ok r52433; norm_num)
private theorem cover : Covers (52433^3) roots:=by
  rw [show roots=r52433.rs by decide +kernel]
  exact cv52433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52433 12006241 28145391862373=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52433 12006241 116004433604364=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52433 12006241 59535550797339=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52433 12006241 84614274669398=false := by decide +kernel
theorem low52433 : SquareGoal 52433:=by
  apply via_roots (ps:=mods) (T:=12006241) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
