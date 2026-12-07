import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11218098570273,26071733666656,2058183364800,35231648872129]
private def r33409 : RootData:=⟨33409,11218098570273⟩
private theorem cv33409 : Covers (33409^3) r33409.rs := r33409.cover (by unfold RootData.ok r33409; norm_num)
private theorem cover : Covers (33409^3) roots:=by
  rw [show roots=r33409.rs by decide +kernel]
  exact cv33409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33409 6106540 11218098570273=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33409 6106540 26071733666656=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33409 6106540 2058183364800=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33409 6106540 35231648872129=false := by decide +kernel
theorem low33409 : SquareGoal 33409:=by
  apply via_roots (ps:=mods) (T:=6106540) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
