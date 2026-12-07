import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28340407339078,5223454339515,3068406213351,30495455465242]
private def r32257 : RootData:=⟨32257,28340407339078⟩
private theorem cv32257 : Covers (32257^3) r32257.rs := r32257.cover (by unfold RootData.ok r32257; norm_num)
private theorem cover : Covers (32257^3) roots:=by
  rw [show roots=r32257.rs by decide +kernel]
  exact cv32257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32257 5793432 28340407339078=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32257 5793432 5223454339515=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32257 5793432 3068406213351=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32257 5793432 30495455465242=false := by decide +kernel
theorem low32257 : SquareGoal 32257:=by
  apply via_roots (ps:=mods) (T:=5793432) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
