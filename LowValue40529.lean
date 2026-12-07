import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[37495704792590,29077224163299,59748264662769,6824664293120]
private def r40529 : RootData:=⟨40529,37495704792590⟩
private theorem cv40529 : Covers (40529^3) r40529.rs := r40529.cover (by unfold RootData.ok r40529; norm_num)
private theorem cover : Covers (40529^3) roots:=by
  rw [show roots=r40529.rs by decide +kernel]
  exact cv40529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40529 8159223 37495704792590=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40529 8159223 29077224163299=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40529 8159223 59748264662769=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40529 8159223 6824664293120=false := by decide +kernel
theorem low40529 : SquareGoal 40529:=by
  apply via_roots (ps:=mods) (T:=8159223) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
