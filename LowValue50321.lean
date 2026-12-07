import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[122116269328311,5306719897850,28276176097779,99146813128382]
private def r50321 : RootData:=⟨50321,122116269328311⟩
private theorem cv50321 : Covers (50321^3) r50321.rs := r50321.cover (by unfold RootData.ok r50321; norm_num)
private theorem cover : Covers (50321^3) roots:=by
  rw [show roots=r50321.rs by decide +kernel]
  exact cv50321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50321 11288179 122116269328311=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50321 11288179 5306719897850=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50321 11288179 28276176097779=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50321 11288179 99146813128382=false := by decide +kernel
theorem low50321 : SquareGoal 50321:=by
  apply via_roots (ps:=mods) (T:=11288179) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
