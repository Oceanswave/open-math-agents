import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[44962048422509,41817393751908,54604398255519,32175043918898]
private def r44273 : RootData:=⟨44273,44962048422509⟩
private theorem cv44273 : Covers (44273^3) r44273.rs := r44273.cover (by unfold RootData.ok r44273; norm_num)
private theorem cover : Covers (44273^3) roots:=by
  rw [show roots=r44273.rs by decide +kernel]
  exact cv44273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44273 9315548 44962048422509=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44273 9315548 41817393751908=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44273 9315548 54604398255519=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44273 9315548 32175043918898=false := by decide +kernel
theorem low44273 : SquareGoal 44273:=by
  apply via_roots (ps:=mods) (T:=9315548) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
