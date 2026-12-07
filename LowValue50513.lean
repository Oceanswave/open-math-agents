import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[6015561608707,122871548746990,62485649236653,66401461119044]
private def r50513 : RootData:=⟨50513,6015561608707⟩
private theorem cv50513 : Covers (50513^3) r50513.rs := r50513.cover (by unfold RootData.ok r50513; norm_num)
private theorem cover : Covers (50513^3) roots:=by
  rw [show roots=r50513.rs by decide +kernel]
  exact cv50513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50513 11352845 6015561608707=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50513 11352845 122871548746990=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50513 11352845 62485649236653=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50513 11352845 66401461119044=false := by decide +kernel
theorem low50513 : SquareGoal 50513:=by
  apply via_roots (ps:=mods) (T:=11352845) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
