import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[85237207118773,8098508262108,39935288120129,53400427260752]
private def r45361 : RootData:=⟨45361,85237207118773⟩
private theorem cv45361 : Covers (45361^3) r45361.rs := r45361.cover (by unfold RootData.ok r45361; norm_num)
private theorem cover : Covers (45361^3) roots:=by
  rw [show roots=r45361.rs by decide +kernel]
  exact cv45361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45361 9661041 85237207118773=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45361 9661041 8098508262108=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45361 9661041 39935288120129=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45361 9661041 53400427260752=false := by decide +kernel
theorem low45361 : SquareGoal 45361:=by
  apply via_roots (ps:=mods) (T:=9661041) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
