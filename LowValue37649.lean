import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[21715847528288,31649622142161,44880617355581,8484852314868]
private def r37649 : RootData:=⟨37649,21715847528288⟩
private theorem cv37649 : Covers (37649^3) r37649.rs := r37649.cover (by unfold RootData.ok r37649; norm_num)
private theorem cover : Covers (37649^3) roots:=by
  rw [show roots=r37649.rs by decide +kernel]
  exact cv37649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37649 7305167 21715847528288=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37649 7305167 31649622142161=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37649 7305167 44880617355581=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37649 7305167 8484852314868=false := by decide +kernel
theorem low37649 : SquareGoal 37649:=by
  apply via_roots (ps:=mods) (T:=7305167) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
