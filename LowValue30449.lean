import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[26827514118689,1403020490160,27088282335999,1142252272850]
private def r30449 : RootData:=⟨30449,26827514118689⟩
private theorem cv30449 : Covers (30449^3) r30449.rs := r30449.cover (by unfold RootData.ok r30449; norm_num)
private theorem cover : Covers (30449^3) roots:=by
  rw [show roots=r30449.rs by decide +kernel]
  exact cv30449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30449 5313241 26827514118689=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30449 5313241 1403020490160=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30449 5313241 27088282335999=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30449 5313241 1142252272850=false := by decide +kernel
theorem low30449 : SquareGoal 30449:=by
  apply via_roots (ps:=mods) (T:=5313241) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
