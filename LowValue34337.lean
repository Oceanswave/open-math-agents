import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12977929721657,27506408589096,12013492949756,28470845360997]
private def r34337 : RootData:=⟨34337,12977929721657⟩
private theorem cv34337 : Covers (34337^3) r34337.rs := r34337.cover (by unfold RootData.ok r34337; norm_num)
private theorem cover : Covers (34337^3) roots:=by
  rw [show roots=r34337.rs by decide +kernel]
  exact cv34337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34337 6362730 12977929721657=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34337 6362730 27506408589096=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34337 6362730 12013492949756=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34337 6362730 28470845360997=false := by decide +kernel
theorem low34337 : SquareGoal 34337:=by
  apply via_roots (ps:=mods) (T:=6362730) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
