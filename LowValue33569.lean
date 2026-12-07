import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[19248893919155,18579265639854,37774395408003,53764151006]
private def r33569 : RootData:=⟨33569,19248893919155⟩
private theorem cv33569 : Covers (33569^3) r33569.rs := r33569.cover (by unfold RootData.ok r33569; norm_num)
private theorem cover : Covers (33569^3) roots:=by
  rw [show roots=r33569.rs by decide +kernel]
  exact cv33569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33569 6150460 19248893919155=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33569 6150460 18579265639854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33569 6150460 37774395408003=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33569 6150460 53764151006=false := by decide +kernel
theorem low33569 : SquareGoal 33569:=by
  apply via_roots (ps:=mods) (T:=6150460) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
