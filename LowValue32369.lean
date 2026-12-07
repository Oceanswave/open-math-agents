import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12118567672872,21796122026537,26289676347998,7625013351411]
private def r32369 : RootData:=⟨32369,12118567672872⟩
private theorem cv32369 : Covers (32369^3) r32369.rs := r32369.cover (by unfold RootData.ok r32369; norm_num)
private theorem cover : Covers (32369^3) roots:=by
  rw [show roots=r32369.rs by decide +kernel]
  exact cv32369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32369 5823632 12118567672872=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32369 5823632 21796122026537=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32369 5823632 26289676347998=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32369 5823632 7625013351411=false := by decide +kernel
theorem low32369 : SquareGoal 32369:=by
  apply via_roots (ps:=mods) (T:=5823632) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
