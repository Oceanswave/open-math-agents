import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[62762979717928,4204951868601,27711488258991,39256443327538]
private def r40609 : RootData:=⟨40609,62762979717928⟩
private theorem cv40609 : Covers (40609^3) r40609.rs := r40609.cover (by unfold RootData.ok r40609; norm_num)
private theorem cover : Covers (40609^3) roots:=by
  rw [show roots=r40609.rs by decide +kernel]
  exact cv40609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40609 8183393 62762979717928=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40609 8183393 4204951868601=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40609 8183393 27711488258991=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40609 8183393 39256443327538=false := by decide +kernel
theorem low40609 : SquareGoal 40609:=by
  apply via_roots (ps:=mods) (T:=8183393) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
