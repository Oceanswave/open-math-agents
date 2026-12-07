import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[21389611078227,123818493956254,3150981004946,142057124029535]
private def r52561 : RootData:=⟨52561,21389611078227⟩
private theorem cv52561 : Covers (52561^3) r52561.rs := r52561.cover (by unfold RootData.ok r52561; norm_num)
private theorem cover : Covers (52561^3) roots:=by
  rw [show roots=r52561.rs by decide +kernel]
  exact cv52561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52561 12050232 21389611078227=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52561 12050232 123818493956254=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52561 12050232 3150981004946=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52561 12050232 142057124029535=false := by decide +kernel
theorem low52561 : SquareGoal 52561:=by
  apply via_roots (ps:=mods) (T:=12050232) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
