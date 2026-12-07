import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[64646186566380,89629067620757,107988322552789,46286931634348]
private def r53633 : RootData:=⟨53633,64646186566380⟩
private theorem cv53633 : Covers (53633^3) r53633.rs := r53633.cover (by unfold RootData.ok r53633; norm_num)
private theorem cover : Covers (53633^3) roots:=by
  rw [show roots=r53633.rs by decide +kernel]
  exact cv53633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53633 12420759 64646186566380=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53633 12420759 89629067620757=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53633 12420759 107988322552789=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53633 12420759 46286931634348=false := by decide +kernel
theorem low53633 : SquareGoal 53633:=by
  apply via_roots (ps:=mods) (T:=12420759) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
