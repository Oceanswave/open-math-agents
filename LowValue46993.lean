import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11731253049792,92045364858865,77438524782504,26338093126153]
private def r46993 : RootData:=⟨46993,11731253049792⟩
private theorem cv46993 : Covers (46993^3) r46993.rs := r46993.cover (by unfold RootData.ok r46993; norm_num)
private theorem cover : Covers (46993^3) roots:=by
  rw [show roots=r46993.rs by decide +kernel]
  exact cv46993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46993 10187080 11731253049792=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46993 10187080 92045364858865=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46993 10187080 77438524782504=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46993 10187080 26338093126153=false := by decide +kernel
theorem low46993 : SquareGoal 46993:=by
  apply via_roots (ps:=mods) (T:=10187080) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
