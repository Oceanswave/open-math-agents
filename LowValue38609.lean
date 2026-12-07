import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14951563049392,42601131251137,18922717214769,38629977085760]
private def r38609 : RootData:=⟨38609,14951563049392⟩
private theorem cv38609 : Covers (38609^3) r38609.rs := r38609.cover (by unfold RootData.ok r38609; norm_num)
private theorem cover : Covers (38609^3) roots:=by
  rw [show roots=r38609.rs by decide +kernel]
  exact cv38609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38609 7586349 14951563049392=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38609 7586349 42601131251137=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38609 7586349 18922717214769=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38609 7586349 38629977085760=false := by decide +kernel
theorem low38609 : SquareGoal 38609:=by
  apply via_roots (ps:=mods) (T:=7586349) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
