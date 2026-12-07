import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22285217098277,97516066822796,111850032410287,7951251510786]
private def r49297 : RootData:=⟨49297,22285217098277⟩
private theorem cv49297 : Covers (49297^3) r49297.rs := r49297.cover (by unfold RootData.ok r49297; norm_num)
private theorem cover : Covers (49297^3) roots:=by
  rw [show roots=r49297.rs by decide +kernel]
  exact cv49297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49297 10945377 22285217098277=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49297 10945377 97516066822796=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49297 10945377 111850032410287=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49297 10945377 7951251510786=false := by decide +kernel
theorem low49297 : SquareGoal 49297:=by
  apply via_roots (ps:=mods) (T:=10945377) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
