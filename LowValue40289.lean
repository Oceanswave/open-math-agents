import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[35150608635413,30246638022156,28071596073048,37325650584521]
private def r40289 : RootData:=⟨40289,35150608635413⟩
private theorem cv40289 : Covers (40289^3) r40289.rs := r40289.cover (by unfold RootData.ok r40289; norm_num)
private theorem cover : Covers (40289^3) roots:=by
  rw [show roots=r40289.rs by decide +kernel]
  exact cv40289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40289 8086856 35150608635413=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40289 8086856 30246638022156=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40289 8086856 28071596073048=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40289 8086856 37325650584521=false := by decide +kernel
theorem low40289 : SquareGoal 40289:=by
  apply via_roots (ps:=mods) (T:=8086856) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
