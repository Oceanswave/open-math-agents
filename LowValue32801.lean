import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[15281142763079,20009636855322,18559770075549,16731009542852]
private def r32801 : RootData:=⟨32801,15281142763079⟩
private theorem cv32801 : Covers (32801^3) r32801.rs := r32801.cover (by unfold RootData.ok r32801; norm_num)
private theorem cover : Covers (32801^3) roots:=by
  rw [show roots=r32801.rs by decide +kernel]
  exact cv32801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32801 5940604 15281142763079=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32801 5940604 20009636855322=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32801 5940604 18559770075549=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32801 5940604 16731009542852=false := by decide +kernel
theorem low32801 : SquareGoal 32801:=by
  apply via_roots (ps:=mods) (T:=5940604) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
