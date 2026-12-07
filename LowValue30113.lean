import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[25759799974917,1546450677980,4952424120389,22353826532508]
private def r30113 : RootData:=⟨30113,25759799974917⟩
private theorem cv30113 : Covers (30113^3) r30113.rs := r30113.cover (by unfold RootData.ok r30113; norm_num)
private theorem cover : Covers (30113^3) roots:=by
  rw [show roots=r30113.rs by decide +kernel]
  exact cv30113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30113 5225538 25759799974917=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30113 5225538 1546450677980=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30113 5225538 4952424120389=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30113 5225538 22353826532508=false := by decide +kernel
theorem low30113 : SquareGoal 30113:=by
  apply via_roots (ps:=mods) (T:=5225538) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
