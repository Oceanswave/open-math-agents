import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[39273477410866,57056675347455,62303516782176,34026635976145]
private def r45841 : RootData:=⟨45841,39273477410866⟩
private theorem cv45841 : Covers (45841^3) r45841.rs := r45841.cover (by unfold RootData.ok r45841; norm_num)
private theorem cover : Covers (45841^3) roots:=by
  rw [show roots=r45841.rs by decide +kernel]
  exact cv45841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45841 9814792 39273477410866=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45841 9814792 57056675347455=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45841 9814792 62303516782176=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45841 9814792 34026635976145=false := by decide +kernel
theorem low45841 : SquareGoal 45841:=by
  apply via_roots (ps:=mods) (T:=9814792) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
