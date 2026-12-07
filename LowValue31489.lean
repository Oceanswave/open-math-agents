import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[18924053478600,12299088704569,12843158300932,18379983882237]
private def r31489 : RootData:=⟨31489,18924053478600⟩
private theorem cv31489 : Covers (31489^3) r31489.rs := r31489.cover (by unfold RootData.ok r31489; norm_num)
private theorem cover : Covers (31489^3) roots:=by
  rw [show roots=r31489.rs by decide +kernel]
  exact cv31489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31489 5587767 18924053478600=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31489 5587767 12299088704569=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31489 5587767 12843158300932=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31489 5587767 18379983882237=false := by decide +kernel
theorem low31489 : SquareGoal 31489:=by
  apply via_roots (ps:=mods) (T:=5587767) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
