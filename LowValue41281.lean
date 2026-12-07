import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[52344456226577,18003361164464,7327873718028,63019943673013]
private def r41281 : RootData:=⟨41281,52344456226577⟩
private theorem cv41281 : Covers (41281^3) r41281.rs := r41281.cover (by unfold RootData.ok r41281; norm_num)
private theorem cover : Covers (41281^3) roots:=by
  rw [show roots=r41281.rs by decide +kernel]
  exact cv41281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41281 8387360 52344456226577=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41281 8387360 18003361164464=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41281 8387360 7327873718028=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41281 8387360 63019943673013=false := by decide +kernel
theorem low41281 : SquareGoal 41281:=by
  apply via_roots (ps:=mods) (T:=8387360) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
