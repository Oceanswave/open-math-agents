import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[137863260646228,86855043949350,21510760960412,50171603465997,66180896219819,15172679522941,102864336703172,131525179208757,1056790083421,103084513555712,37740230566774,66401073072359,49951426613457,151979150085748,86634867096810,115295709602395]
private def r89 : RootData:=⟨89,270241⟩
private theorem cv89 : Covers (89^3) r89.rs := r89.cover (by unfold RootData.ok r89; norm_num)
private def r601 : RootData:=⟨601,35876153⟩
private theorem cv601 : Covers (601^3) r601.rs := r601.cover (by unfold RootData.ok r601; norm_num)
private theorem cover : Covers (53489^3) roots:=by
  rw [show roots=compose (89^3) (601^3) r89.rs r601.rs by decide +kernel,show 53489^3=89^3*601^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv89 cv601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53489 12370769 137863260646228=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53489 12370769 86855043949350=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53489 12370769 21510760960412=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53489 12370769 50171603465997=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 53489 12370769 66180896219819=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 53489 12370769 15172679522941=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 53489 12370769 102864336703172=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 53489 12370769 131525179208757=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 53489 12370769 1056790083421=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 53489 12370769 103084513555712=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 53489 12370769 37740230566774=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 53489 12370769 66401073072359=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 53489 12370769 49951426613457=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 53489 12370769 151979150085748=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 53489 12370769 86634867096810=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 53489 12370769 115295709602395=false := by decide +kernel
theorem low53489 : SquareGoal 53489:=by
  apply via_roots (ps:=mods) (T:=12370769) (by decide) (by decide) (by decide) cover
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
