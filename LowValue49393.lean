import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[75999945453928,44502598247529,18273489845469,102229053855988]
private def r49393 : RootData:=⟨49393,75999945453928⟩
private theorem cv49393 : Covers (49393^3) r49393.rs := r49393.cover (by unfold RootData.ok r49393; norm_num)
private theorem cover : Covers (49393^3) roots:=by
  rw [show roots=r49393.rs by decide +kernel]
  exact cv49393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49393 10977365 75999945453928=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49393 10977365 44502598247529=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49393 10977365 18273489845469=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49393 10977365 102229053855988=false := by decide +kernel
theorem low49393 : SquareGoal 49393:=by
  apply via_roots (ps:=mods) (T:=10977365) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
