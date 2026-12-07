import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[100780389672850,1834585147663,74875140467054,27739834353459]
private def r46817 : RootData:=⟨46817,100780389672850⟩
private theorem cv46817 : Covers (46817^3) r46817.rs := r46817.cover (by unfold RootData.ok r46817; norm_num)
private theorem cover : Covers (46817^3) roots:=by
  rw [show roots=r46817.rs by decide +kernel]
  exact cv46817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46817 10129904 100780389672850=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46817 10129904 1834585147663=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46817 10129904 74875140467054=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46817 10129904 27739834353459=false := by decide +kernel
theorem low46817 : SquareGoal 46817:=by
  apply via_roots (ps:=mods) (T:=10129904) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
