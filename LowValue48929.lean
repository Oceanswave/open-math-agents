import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[7455778603078,11333559961887,33444233667869,102483432566185,105804767707202,109682549066011,14654895102904,83694094001220,58355893412812,62233674771621,84344348477603,36245219706830,54904652897468,58782434256277,80893107962259,32793979191486]
private def r113 : RootData:=⟨113,823562⟩
private theorem cv113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
private def r433 : RootData:=⟨433,37219735⟩
private theorem cv433 : Covers (433^3) r433.rs := r433.cover (by unfold RootData.ok r433; norm_num)
private theorem cover : Covers (48929^3) roots:=by
  rw [show roots=compose (113^3) (433^3) r113.rs r433.rs by decide +kernel,show 48929^3=113^3*433^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv113 cv433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48929 10823046 7455778603078=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48929 10823046 11333559961887=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48929 10823046 33444233667869=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48929 10823046 102483432566185=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 48929 10823046 105804767707202=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 48929 10823046 109682549066011=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 48929 10823046 14654895102904=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 48929 10823046 83694094001220=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 48929 10823046 58355893412812=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 48929 10823046 62233674771621=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 48929 10823046 84344348477603=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 48929 10823046 36245219706830=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 48929 10823046 54904652897468=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 48929 10823046 58782434256277=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 48929 10823046 80893107962259=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 48929 10823046 32793979191486=false := by decide +kernel
theorem low48929 : SquareGoal 48929:=by
  apply via_roots (ps:=mods) (T:=10823046) (by decide) (by decide) (by decide) cover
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
