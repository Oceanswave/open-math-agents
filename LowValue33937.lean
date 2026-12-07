import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[15880407989427,23205512598526,4933334845524,34152585742429]
private def r33937 : RootData:=⟨33937,15880407989427⟩
private theorem cv33937 : Covers (33937^3) r33937.rs := r33937.cover (by unfold RootData.ok r33937; norm_num)
private theorem cover : Covers (33937^3) roots:=by
  rw [show roots=r33937.rs by decide +kernel]
  exact cv33937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33937 6251873 15880407989427=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33937 6251873 23205512598526=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33937 6251873 4933334845524=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33937 6251873 34152585742429=false := by decide +kernel
theorem low33937 : SquareGoal 33937:=by
  apply via_roots (ps:=mods) (T:=6251873) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
