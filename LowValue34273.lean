import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28325115942479,11933270361938,8741453360388,31516932944029]
private def r34273 : RootData:=⟨34273,28325115942479⟩
private theorem cv34273 : Covers (34273^3) r34273.rs := r34273.cover (by unfold RootData.ok r34273; norm_num)
private theorem cover : Covers (34273^3) roots:=by
  rw [show roots=r34273.rs by decide +kernel]
  exact cv34273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34273 6344949 28325115942479=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34273 6344949 11933270361938=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34273 6344949 8741453360388=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34273 6344949 31516932944029=false := by decide +kernel
theorem low34273 : SquareGoal 34273:=by
  apply via_roots (ps:=mods) (T:=6344949) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
