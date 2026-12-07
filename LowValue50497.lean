import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[103860014215766,24904659897707,121185192135846,7579481977627]
private def r50497 : RootData:=⟨50497,103860014215766⟩
private theorem cv50497 : Covers (50497^3) r50497.rs := r50497.cover (by unfold RootData.ok r50497; norm_num)
private theorem cover : Covers (50497^3) roots:=by
  rw [show roots=r50497.rs by decide +kernel]
  exact cv50497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50497 11347452 103860014215766=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50497 11347452 24904659897707=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50497 11347452 121185192135846=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50497 11347452 7579481977627=false := by decide +kernel
theorem low50497 : SquareGoal 50497:=by
  apply via_roots (ps:=mods) (T:=11347452) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
