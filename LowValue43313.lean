import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[67529958247373,13725921417924,38853901729601,42401977935696]
private def r43313 : RootData:=⟨43313,67529958247373⟩
private theorem cv43313 : Covers (43313^3) r43313.rs := r43313.cover (by unfold RootData.ok r43313; norm_num)
private theorem cover : Covers (43313^3) roots:=by
  rw [show roots=r43313.rs by decide +kernel]
  exact cv43313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43313 9014204 67529958247373=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43313 9014204 13725921417924=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43313 9014204 38853901729601=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43313 9014204 42401977935696=false := by decide +kernel
theorem low43313 : SquareGoal 43313:=by
  apply via_roots (ps:=mods) (T:=9014204) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
