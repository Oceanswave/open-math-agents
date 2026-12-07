import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[72758714681220,49864017007021,110439273112950,12183458575291]
private def r49681 : RootData:=⟨49681,72758714681220⟩
private theorem cv49681 : Covers (49681^3) r49681.rs := r49681.cover (by unfold RootData.ok r49681; norm_num)
private theorem cover : Covers (49681^3) roots:=by
  rw [show roots=r49681.rs by decide +kernel]
  exact cv49681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49681 11073514 72758714681220=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49681 11073514 49864017007021=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49681 11073514 110439273112950=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49681 11073514 12183458575291=false := by decide +kernel
theorem low49681 : SquareGoal 49681:=by
  apply via_roots (ps:=mods) (T:=11073514) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
