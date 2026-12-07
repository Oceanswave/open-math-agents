import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[9950733066548,31159329177149,40465041149880,645021093817]
private def r34513 : RootData:=⟨34513,9950733066548⟩
private theorem cv34513 : Covers (34513^3) r34513.rs := r34513.cover (by unfold RootData.ok r34513; norm_num)
private theorem cover : Covers (34513^3) roots:=by
  rw [show roots=r34513.rs by decide +kernel]
  exact cv34513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34513 6411712 9950733066548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34513 6411712 31159329177149=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34513 6411712 40465041149880=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34513 6411712 645021093817=false := by decide +kernel
theorem low34513 : SquareGoal 34513:=by
  apply via_roots (ps:=mods) (T:=6411712) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
