import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[71507919933736,2331634296441,61582707379194,12256846850983]
private def r41953 : RootData:=⟨41953,71507919933736⟩
private theorem cv41953 : Covers (41953^3) r41953.rs := r41953.cover (by unfold RootData.ok r41953; norm_num)
private theorem cover : Covers (41953^3) roots:=by
  rw [show roots=r41953.rs by decide +kernel]
  exact cv41953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41953 8592994 71507919933736=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41953 8592994 2331634296441=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41953 8592994 61582707379194=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41953 8592994 12256846850983=false := by decide +kernel
theorem low41953 : SquareGoal 41953:=by
  apply via_roots (ps:=mods) (T:=8592994) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
