import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[70729965518424,66028069375337,106119684234660,30638350659101]
private def r51521 : RootData:=⟨51521,70729965518424⟩
private theorem cv51521 : Covers (51521^3) r51521.rs := r51521.cover (by unfold RootData.ok r51521; norm_num)
private theorem cover : Covers (51521^3) roots:=by
  rw [show roots=r51521.rs by decide +kernel]
  exact cv51521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51521 11694359 70729965518424=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51521 11694359 66028069375337=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51521 11694359 106119684234660=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51521 11694359 30638350659101=false := by decide +kernel
theorem low51521 : SquareGoal 51521:=by
  apply via_roots (ps:=mods) (T:=11694359) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
