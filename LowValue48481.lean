import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[89118630111024,24831469157617,112285848389488,1664250879153]
private def r48481 : RootData:=⟨48481,89118630111024⟩
private theorem cv48481 : Covers (48481^3) r48481.rs := r48481.cover (by unfold RootData.ok r48481; norm_num)
private theorem cover : Covers (48481^3) roots:=by
  rw [show roots=r48481.rs by decide +kernel]
  exact cv48481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48481 10674741 89118630111024=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48481 10674741 24831469157617=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48481 10674741 112285848389488=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48481 10674741 1664250879153=false := by decide +kernel
theorem low48481 : SquareGoal 48481:=by
  apply via_roots (ps:=mods) (T:=10674741) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
