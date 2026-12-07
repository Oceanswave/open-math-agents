import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[53073462673695,10624613356258,18163246975965,45534829053988]
private def r39937 : RootData:=⟨39937,53073462673695⟩
private theorem cv39937 : Covers (39937^3) r39937.rs := r39937.cover (by unfold RootData.ok r39937; norm_num)
private theorem cover : Covers (39937^3) roots:=by
  rw [show roots=r39937.rs by decide +kernel]
  exact cv39937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39937 7981107 53073462673695=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39937 7981107 10624613356258=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39937 7981107 18163246975965=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39937 7981107 45534829053988=false := by decide +kernel
theorem low39937 : SquareGoal 39937:=by
  apply via_roots (ps:=mods) (T:=7981107) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
