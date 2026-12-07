import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[29292569857740,2264921917061,1231687172235,30325804602566]
private def r31601 : RootData:=⟨31601,29292569857740⟩
private theorem cv31601 : Covers (31601^3) r31601.rs := r31601.cover (by unfold RootData.ok r31601; norm_num)
private theorem cover : Covers (31601^3) roots:=by
  rw [show roots=r31601.rs by decide +kernel]
  exact cv31601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31601 5617605 29292569857740=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31601 5617605 2264921917061=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31601 5617605 1231687172235=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31601 5617605 30325804602566=false := by decide +kernel
theorem low31601 : SquareGoal 31601:=by
  apply via_roots (ps:=mods) (T:=5617605) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
