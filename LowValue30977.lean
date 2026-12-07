import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22192628756951,7532111427882,23708593816592,6016146368241]
private def r30977 : RootData:=⟨30977,22192628756951⟩
private theorem cv30977 : Covers (30977^3) r30977.rs := r30977.cover (by unfold RootData.ok r30977; norm_num)
private theorem cover : Covers (30977^3) roots:=by
  rw [show roots=r30977.rs by decide +kernel]
  exact cv30977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30977 5452040 22192628756951=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30977 5452040 7532111427882=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30977 5452040 23708593816592=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30977 5452040 6016146368241=false := by decide +kernel
theorem low30977 : SquareGoal 30977:=by
  apply via_roots (ps:=mods) (T:=5452040) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
