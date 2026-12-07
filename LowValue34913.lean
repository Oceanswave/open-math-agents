import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[32708464976,42523360621521,2099170439646,40456898646851]
private def r34913 : RootData:=⟨34913,32708464976⟩
private theorem cv34913 : Covers (34913^3) r34913.rs := r34913.cover (by unfold RootData.ok r34913; norm_num)
private theorem cover : Covers (34913^3) roots:=by
  rw [show roots=r34913.rs by decide +kernel]
  exact cv34913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34913 6523501 32708464976=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34913 6523501 42523360621521=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34913 6523501 2099170439646=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34913 6523501 40456898646851=false := by decide +kernel
theorem low34913 : SquareGoal 34913:=by
  apply via_roots (ps:=mods) (T:=6523501) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
