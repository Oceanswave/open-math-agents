import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[6459055962537,19287636989098,7063060712295,18683632239340,28944882000103,41773463026664,29548886749861,41169458276906,20791585819102,33620166845663,21395590568860,33016162095905,14612352143538,27440933170099,15216356893296,26836928420341]
private def r89 : RootData:=⟨89,270241⟩
private theorem cv89 : Covers (89^3) r89.rs := r89.cover (by unfold RootData.ok r89; norm_num)
private def r409 : RootData:=⟨409,61375292⟩
private theorem cv409 : Covers (409^3) r409.rs := r409.cover (by unfold RootData.ok r409; norm_num)
private theorem cover : Covers (36401^3) roots:=by
  rw [show roots=compose (89^3) (409^3) r89.rs r409.rs by decide +kernel,show 36401^3=89^3*409^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv89 cv409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36401 6944963 6459055962537=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36401 6944963 19287636989098=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36401 6944963 7063060712295=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36401 6944963 18683632239340=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 36401 6944963 28944882000103=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 36401 6944963 41773463026664=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 36401 6944963 29548886749861=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 36401 6944963 41169458276906=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 36401 6944963 20791585819102=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 36401 6944963 33620166845663=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 36401 6944963 21395590568860=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 36401 6944963 33016162095905=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 36401 6944963 14612352143538=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 36401 6944963 27440933170099=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 36401 6944963 15216356893296=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 36401 6944963 26836928420341=false := by decide +kernel
theorem low36401 : SquareGoal 36401:=by
  apply via_roots (ps:=mods) (T:=6944963) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
end PowerfulEuclid.Cube.Primitive.Masks
