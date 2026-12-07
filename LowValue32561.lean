import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11732388378432,22789393396049,33001441705106,1520340069375]
private def r32561 : RootData:=⟨32561,11732388378432⟩
private theorem cv32561 : Covers (32561^3) r32561.rs := r32561.cover (by unfold RootData.ok r32561; norm_num)
private theorem cover : Covers (32561^3) roots:=by
  rw [show roots=r32561.rs by decide +kernel]
  exact cv32561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32561 5875523 11732388378432=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32561 5875523 22789393396049=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32561 5875523 33001441705106=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32561 5875523 1520340069375=false := by decide +kernel
theorem low32561 : SquareGoal 32561:=by
  apply via_roots (ps:=mods) (T:=5875523) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
