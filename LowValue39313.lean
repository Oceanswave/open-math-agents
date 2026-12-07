import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28952129100986,31806582936311,8408205767262,52350506270035]
private def r39313 : RootData:=⟨39313,28952129100986⟩
private theorem cv39313 : Covers (39313^3) r39313.rs := r39313.cover (by unfold RootData.ok r39313; norm_num)
private theorem cover : Covers (39313^3) roots:=by
  rw [show roots=r39313.rs by decide +kernel]
  exact cv39313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39313 7794787 28952129100986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39313 7794787 31806582936311=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39313 7794787 8408205767262=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39313 7794787 52350506270035=false := by decide +kernel
theorem low39313 : SquareGoal 39313:=by
  apply via_roots (ps:=mods) (T:=7794787) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
