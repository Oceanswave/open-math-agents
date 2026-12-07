import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[33943017015400,57919036291161,90578204797181,1283848509380]
private def r45121 : RootData:=⟨45121,33943017015400⟩
private theorem cv45121 : Covers (45121^3) r45121.rs := r45121.cover (by unfold RootData.ok r45121; norm_num)
private theorem cover : Covers (45121^3) roots:=by
  rw [show roots=r45121.rs by decide +kernel]
  exact cv45121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45121 9584469 33943017015400=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45121 9584469 57919036291161=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45121 9584469 90578204797181=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45121 9584469 1283848509380=false := by decide +kernel
theorem low45121 : SquareGoal 45121:=by
  apply via_roots (ps:=mods) (T:=9584469) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
