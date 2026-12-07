import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11838090561156,61243727076973,66300792564411,6781025073718]
private def r41809 : RootData:=⟨41809,11838090561156⟩
private theorem cv41809 : Covers (41809^3) r41809.rs := r41809.cover (by unfold RootData.ok r41809; norm_num)
private theorem cover : Covers (41809^3) roots:=by
  rw [show roots=r41809.rs by decide +kernel]
  exact cv41809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41809 8548790 11838090561156=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41809 8548790 61243727076973=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41809 8548790 66300792564411=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41809 8548790 6781025073718=false := by decide +kernel
theorem low41809 : SquareGoal 41809:=by
  apply via_roots (ps:=mods) (T:=8548790) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
