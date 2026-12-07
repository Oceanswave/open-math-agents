import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27165781803254,26131679311883,31568197362373,21729263752764]
private def r37633 : RootData:=⟨37633,27165781803254⟩
private theorem cv37633 : Covers (37633^3) r37633.rs := r37633.cover (by unfold RootData.ok r37633; norm_num)
private theorem cover : Covers (37633^3) roots:=by
  rw [show roots=r37633.rs by decide +kernel]
  exact cv37633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37633 7300511 27165781803254=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37633 7300511 26131679311883=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37633 7300511 31568197362373=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37633 7300511 21729263752764=false := by decide +kernel
theorem low37633 : SquareGoal 37633:=by
  apply via_roots (ps:=mods) (T:=7300511) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
