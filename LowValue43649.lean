import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[49761731350451,33399879937998,68960912954870,14200698333579]
private def r43649 : RootData:=⟨43649,49761731350451⟩
private theorem cv43649 : Covers (43649^3) r43649.rs := r43649.cover (by unfold RootData.ok r43649; norm_num)
private theorem cover : Covers (43649^3) roots:=by
  rw [show roots=r43649.rs by decide +kernel]
  exact cv43649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43649 9119298 49761731350451=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43649 9119298 33399879937998=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43649 9119298 68960912954870=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43649 9119298 14200698333579=false := by decide +kernel
theorem low43649 : SquareGoal 43649:=by
  apply via_roots (ps:=mods) (T:=9119298) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
