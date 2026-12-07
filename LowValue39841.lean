import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[37059771114138,26180058586183,12566898201348,50672931498973]
private def r39841 : RootData:=⟨39841,37059771114138⟩
private theorem cv39841 : Covers (39841^3) r39841.rs := r39841.cover (by unfold RootData.ok r39841; norm_num)
private theorem cover : Covers (39841^3) roots:=by
  rw [show roots=r39841.rs by decide +kernel]
  exact cv39841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39841 7952347 37059771114138=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39841 7952347 26180058586183=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39841 7952347 12566898201348=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39841 7952347 50672931498973=false := by decide +kernel
theorem low39841 : SquareGoal 39841:=by
  apply via_roots (ps:=mods) (T:=7952347) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
