import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27469863119840,81807191176289,34999235099498,74277819196631]
private def r47809 : RootData:=⟨47809,27469863119840⟩
private theorem cv47809 : Covers (47809^3) r47809.rs := r47809.cover (by unfold RootData.ok r47809; norm_num)
private theorem cover : Covers (47809^3) roots:=by
  rw [show roots=r47809.rs by decide +kernel]
  exact cv47809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47809 10453566 27469863119840=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47809 10453566 81807191176289=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47809 10453566 34999235099498=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47809 10453566 74277819196631=false := by decide +kernel
theorem low47809 : SquareGoal 47809:=by
  apply via_roots (ps:=mods) (T:=10453566) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
