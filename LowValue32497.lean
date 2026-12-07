import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24592025851866,9726593775607,33145887888114,1172731739359]
private def r32497 : RootData:=⟨32497,24592025851866⟩
private theorem cv32497 : Covers (32497^3) r32497.rs := r32497.cover (by unfold RootData.ok r32497; norm_num)
private theorem cover : Covers (32497^3) roots:=by
  rw [show roots=r32497.rs by decide +kernel]
  exact cv32497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32497 5858209 24592025851866=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32497 5858209 9726593775607=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32497 5858209 33145887888114=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32497 5858209 1172731739359=false := by decide +kernel
theorem low32497 : SquareGoal 32497:=by
  apply via_roots (ps:=mods) (T:=5858209) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
