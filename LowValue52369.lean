import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[81680655074468,61941964284941,47456353801904,96166265557505]
private def r52369 : RootData:=⟨52369,81680655074468⟩
private theorem cv52369 : Covers (52369^3) r52369.rs := r52369.cover (by unfold RootData.ok r52369; norm_num)
private theorem cover : Covers (52369^3) roots:=by
  rw [show roots=r52369.rs by decide +kernel]
  exact cv52369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52369 11984265 81680655074468=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52369 11984265 61941964284941=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52369 11984265 47456353801904=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52369 11984265 96166265557505=false := by decide +kernel
theorem low52369 : SquareGoal 52369:=by
  apply via_roots (ps:=mods) (T:=11984265) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
