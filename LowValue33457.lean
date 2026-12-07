import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17819995022886,19630795472107,8517852762414,28932937732579]
private def r33457 : RootData:=⟨33457,17819995022886⟩
private theorem cv33457 : Covers (33457^3) r33457.rs := r33457.cover (by unfold RootData.ok r33457; norm_num)
private theorem cover : Covers (33457^3) roots:=by
  rw [show roots=r33457.rs by decide +kernel]
  exact cv33457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33457 6119705 17819995022886=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33457 6119705 19630795472107=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33457 6119705 8517852762414=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33457 6119705 28932937732579=false := by decide +kernel
theorem low33457 : SquareGoal 33457:=by
  apply via_roots (ps:=mods) (T:=6119705) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
