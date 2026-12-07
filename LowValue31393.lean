import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11457359963081,19481083492376,28659255871190,2279187584267]
private def r31393 : RootData:=⟨31393,11457359963081⟩
private theorem cv31393 : Covers (31393^3) r31393.rs := r31393.cover (by unfold RootData.ok r31393; norm_num)
private theorem cover : Covers (31393^3) roots:=by
  rw [show roots=r31393.rs by decide +kernel]
  exact cv31393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31393 5562233 11457359963081=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31393 5562233 19481083492376=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31393 5562233 28659255871190=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31393 5562233 2279187584267=false := by decide +kernel
theorem low31393 : SquareGoal 31393:=by
  apply via_roots (ps:=mods) (T:=5562233) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
