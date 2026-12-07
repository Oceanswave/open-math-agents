import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14609783750171,50243581275062,12294813631025,52558551394208]
private def r40177 : RootData:=⟨40177,14609783750171⟩
private theorem cv40177 : Covers (40177^3) r40177.rs := r40177.cover (by unfold RootData.ok r40177; norm_num)
private theorem cover : Covers (40177^3) roots:=by
  rw [show roots=r40177.rs by decide +kernel]
  exact cv40177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40177 8053158 14609783750171=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40177 8053158 50243581275062=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40177 8053158 12294813631025=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40177 8053158 52558551394208=false := by decide +kernel
theorem low40177 : SquareGoal 40177:=by
  apply via_roots (ps:=mods) (T:=8053158) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
