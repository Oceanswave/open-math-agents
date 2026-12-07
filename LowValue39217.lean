import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[48041199344742,12273491286571,21252552584509,39062138046804]
private def r39217 : RootData:=⟨39217,48041199344742⟩
private theorem cv39217 : Covers (39217^3) r39217.rs := r39217.cover (by unfold RootData.ok r39217; norm_num)
private theorem cover : Covers (39217^3) roots:=by
  rw [show roots=r39217.rs by decide +kernel]
  exact cv39217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39217 7766253 48041199344742=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39217 7766253 12273491286571=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39217 7766253 21252552584509=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39217 7766253 39062138046804=false := by decide +kernel
theorem low39217 : SquareGoal 39217:=by
  apply via_roots (ps:=mods) (T:=7766253) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
