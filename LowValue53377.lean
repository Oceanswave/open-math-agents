import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[67584981972290,84491649121343,11989764281706,140086866811927]
private def r53377 : RootData:=⟨53377,67584981972290⟩
private theorem cv53377 : Covers (53377^3) r53377.rs := r53377.cover (by unfold RootData.ok r53377; norm_num)
private theorem cover : Covers (53377^3) roots:=by
  rw [show roots=r53377.rs by decide +kernel]
  exact cv53377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53377 12331935 67584981972290=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53377 12331935 84491649121343=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53377 12331935 11989764281706=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53377 12331935 140086866811927=false := by decide +kernel
theorem low53377 : SquareGoal 53377:=by
  apply via_roots (ps:=mods) (T:=12331935) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
