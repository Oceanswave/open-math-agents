import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[76058278197279,12903149469442,56667569583346,32293858083375]
private def r44641 : RootData:=⟨44641,76058278197279⟩
private theorem cv44641 : Covers (44641^3) r44641.rs := r44641.cover (by unfold RootData.ok r44641; norm_num)
private theorem cover : Covers (44641^3) roots:=by
  rw [show roots=r44641.rs by decide +kernel]
  exact cv44641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44641 9431936 76058278197279=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44641 9431936 12903149469442=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44641 9431936 56667569583346=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44641 9431936 32293858083375=false := by decide +kernel
theorem low44641 : SquareGoal 44641:=by
  apply via_roots (ps:=mods) (T:=9431936) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
