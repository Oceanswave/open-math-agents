import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[29431594893900,9213731200229,21857413962730,16787912131399]
private def r33809 : RootData:=⟨33809,29431594893900⟩
private theorem cv33809 : Covers (33809^3) r33809.rs := r33809.cover (by unfold RootData.ok r33809; norm_num)
private theorem cover : Covers (33809^3) roots:=by
  rw [show roots=r33809.rs by decide +kernel]
  exact cv33809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33809 6216536 29431594893900=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33809 6216536 9213731200229=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33809 6216536 21857413962730=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33809 6216536 16787912131399=false := by decide +kernel
theorem low33809 : SquareGoal 33809:=by
  apply via_roots (ps:=mods) (T:=6216536) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
