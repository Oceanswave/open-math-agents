import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[16463936073825,40376204959024,27703690345621,29136450687228]
private def r38449 : RootData:=⟨38449,16463936073825⟩
private theorem cv38449 : Covers (38449^3) r38449.rs := r38449.cover (by unfold RootData.ok r38449; norm_num)
private theorem cover : Covers (38449^3) roots:=by
  rw [show roots=r38449.rs by decide +kernel]
  exact cv38449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38449 7539240 16463936073825=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38449 7539240 40376204959024=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38449 7539240 27703690345621=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38449 7539240 29136450687228=false := by decide +kernel
theorem low38449 : SquareGoal 38449:=by
  apply via_roots (ps:=mods) (T:=7539240) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
