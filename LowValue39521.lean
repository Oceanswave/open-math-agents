import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[30927408865060,30800814152701,51387991795663,10340231222098]
private def r39521 : RootData:=⟨39521,30927408865060⟩
private theorem cv39521 : Covers (39521^3) r39521.rs := r39521.cover (by unfold RootData.ok r39521; norm_num)
private theorem cover : Covers (39521^3) roots:=by
  rw [show roots=r39521.rs by decide +kernel]
  exact cv39521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39521 7856731 30927408865060=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39521 7856731 30800814152701=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39521 7856731 51387991795663=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39521 7856731 10340231222098=false := by decide +kernel
theorem low39521 : SquareGoal 39521:=by
  apply via_roots (ps:=mods) (T:=7856731) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
