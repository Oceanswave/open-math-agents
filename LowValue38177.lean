import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[13011133083674,42631207967559,39544188864242,16098152186991]
private def r38177 : RootData:=⟨38177,13011133083674⟩
private theorem cv38177 : Covers (38177^3) r38177.rs := r38177.cover (by unfold RootData.ok r38177; norm_num)
private theorem cover : Covers (38177^3) roots:=by
  rw [show roots=r38177.rs by decide +kernel]
  exact cv38177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38177 7459379 13011133083674=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38177 7459379 42631207967559=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38177 7459379 39544188864242=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38177 7459379 16098152186991=false := by decide +kernel
theorem low38177 : SquareGoal 38177:=by
  apply via_roots (ps:=mods) (T:=7459379) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
