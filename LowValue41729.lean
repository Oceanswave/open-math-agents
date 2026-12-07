import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[2886657847252,69776443816237,19156971691627,53506129971862]
private def r41729 : RootData:=⟨41729,2886657847252⟩
private theorem cv41729 : Covers (41729^3) r41729.rs := r41729.cover (by unfold RootData.ok r41729; norm_num)
private theorem cover : Covers (41729^3) roots:=by
  rw [show roots=r41729.rs by decide +kernel]
  exact cv41729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41729 8524265 2886657847252=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41729 8524265 69776443816237=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41729 8524265 19156971691627=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41729 8524265 53506129971862=false := by decide +kernel
theorem low41729 : SquareGoal 41729:=by
  apply via_roots (ps:=mods) (T:=8524265) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
