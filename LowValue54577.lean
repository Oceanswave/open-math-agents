import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[66452672041654,96113050556379,41819068299478,120746654298555]
private def r54577 : RootData:=⟨54577,66452672041654⟩
private theorem cv54577 : Covers (54577^3) r54577.rs := r54577.cover (by unfold RootData.ok r54577; norm_num)
private theorem cover : Covers (54577^3) roots:=by
  rw [show roots=r54577.rs by decide +kernel]
  exact cv54577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54577 12750126 66452672041654=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54577 12750126 96113050556379=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54577 12750126 41819068299478=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54577 12750126 120746654298555=false := by decide +kernel
theorem low54577 : SquareGoal 54577:=by
  apply via_roots (ps:=mods) (T:=12750126) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
