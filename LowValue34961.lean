import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[15613212826519,27118621819162,39690930702833,3040903942848]
private def r34961 : RootData:=⟨34961,15613212826519⟩
private theorem cv34961 : Covers (34961^3) r34961.rs := r34961.cover (by unfold RootData.ok r34961; norm_num)
private theorem cover : Covers (34961^3) roots:=by
  rw [show roots=r34961.rs by decide +kernel]
  exact cv34961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34961 6536959 15613212826519=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34961 6536959 27118621819162=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34961 6536959 39690930702833=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34961 6536959 3040903942848=false := by decide +kernel
theorem low34961 : SquareGoal 34961:=by
  apply via_roots (ps:=mods) (T:=6536959) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
