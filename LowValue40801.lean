import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[66902364209308,1019941833093,42216669885091,25705636157310]
private def r40801 : RootData:=⟨40801,66902364209308⟩
private theorem cv40801 : Covers (40801^3) r40801.rs := r40801.cover (by unfold RootData.ok r40801; norm_num)
private theorem cover : Covers (40801^3) roots:=by
  rw [show roots=r40801.rs by decide +kernel]
  exact cv40801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40801 8241499 66902364209308=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40801 8241499 1019941833093=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40801 8241499 42216669885091=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40801 8241499 25705636157310=false := by decide +kernel
theorem low40801 : SquareGoal 40801:=by
  apply via_roots (ps:=mods) (T:=8241499) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
