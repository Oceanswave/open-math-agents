import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[33041355059779,4141428293854,24524831533534,12657951820099]
private def r33377 : RootData:=⟨33377,33041355059779⟩
private theorem cv33377 : Covers (33377^3) r33377.rs := r33377.cover (by unfold RootData.ok r33377; norm_num)
private theorem cover : Covers (33377^3) roots:=by
  rw [show roots=r33377.rs by decide +kernel]
  exact cv33377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33377 6097768 33041355059779=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33377 6097768 4141428293854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33377 6097768 24524831533534=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33377 6097768 12657951820099=false := by decide +kernel
theorem low33377 : SquareGoal 33377:=by
  apply via_roots (ps:=mods) (T:=6097768) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
