import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20890632463396,43730566603293,24678923963479,39942275103210]
private def r40129 : RootData:=⟨40129,20890632463396⟩
private theorem cv40129 : Covers (40129^3) r40129.rs := r40129.cover (by unfold RootData.ok r40129; norm_num)
private theorem cover : Covers (40129^3) roots:=by
  rw [show roots=r40129.rs by decide +kernel]
  exact cv40129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40129 8038731 20890632463396=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40129 8038731 43730566603293=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40129 8038731 24678923963479=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40129 8038731 39942275103210=false := by decide +kernel
theorem low40129 : SquareGoal 40129:=by
  apply via_roots (ps:=mods) (T:=8038731) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
