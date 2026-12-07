import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[52910893376359,6303219504474,44762671608445,14451441272388]
private def r38977 : RootData:=⟨38977,52910893376359⟩
private theorem cv38977 : Covers (38977^3) r38977.rs := r38977.cover (by unfold RootData.ok r38977; norm_num)
private theorem cover : Covers (38977^3) roots:=by
  rw [show roots=r38977.rs by decide +kernel]
  exact cv38977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38977 7695070 52910893376359=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38977 7695070 6303219504474=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38977 7695070 44762671608445=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38977 7695070 14451441272388=false := by decide +kernel
theorem low38977 : SquareGoal 38977:=by
  apply via_roots (ps:=mods) (T:=7695070) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
