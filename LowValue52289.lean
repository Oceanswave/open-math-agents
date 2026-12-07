import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[57981501636152,84983919777417,141530598223616,1434823189953]
private def r52289 : RootData:=⟨52289,57981501636152⟩
private theorem cv52289 : Covers (52289^3) r52289.rs := r52289.cover (by unfold RootData.ok r52289; norm_num)
private theorem cover : Covers (52289^3) roots:=by
  rw [show roots=r52289.rs by decide +kernel]
  exact cv52289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52289 11956814 57981501636152=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52289 11956814 84983919777417=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52289 11956814 141530598223616=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52289 11956814 1434823189953=false := by decide +kernel
theorem low52289 : SquareGoal 52289:=by
  apply via_roots (ps:=mods) (T:=11956814) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
