import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1258169825548,160166432055301,41981192145129,119443409735720]
private def r54449 : RootData:=⟨54449,1258169825548⟩
private theorem cv54449 : Covers (54449^3) r54449.rs := r54449.cover (by unfold RootData.ok r54449; norm_num)
private theorem cover : Covers (54449^3) roots:=by
  rw [show roots=r54449.rs by decide +kernel]
  exact cv54449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54449 12705298 1258169825548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54449 12705298 160166432055301=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54449 12705298 41981192145129=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54449 12705298 119443409735720=false := by decide +kernel
theorem low54449 : SquareGoal 54449:=by
  apply via_roots (ps:=mods) (T:=12705298) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
