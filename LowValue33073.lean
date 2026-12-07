import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28150436515927,8025582444090,5338047271992,30837971688025]
private def r33073 : RootData:=⟨33073,28150436515927⟩
private theorem cv33073 : Covers (33073^3) r33073.rs := r33073.cover (by unfold RootData.ok r33073; norm_num)
private theorem cover : Covers (33073^3) roots:=by
  rw [show roots=r33073.rs by decide +kernel]
  exact cv33073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33073 6014650 28150436515927=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33073 6014650 8025582444090=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33073 6014650 5338047271992=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33073 6014650 30837971688025=false := by decide +kernel
theorem low33073 : SquareGoal 33073:=by
  apply via_roots (ps:=mods) (T:=6014650) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
