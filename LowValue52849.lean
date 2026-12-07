import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[23240962636017,35642952808069,54577109329432,4306806114654,111965192107980,124367182280032,143301338801395,93031035586617,45047757829575,57449748001627,76383904522990,26113601308212,90158396914422,102560387086474,121494543607837,71224240393059]
private def r41 : RootData:=⟨41,22629⟩
private theorem cv41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r1289 : RootData:=⟨1289,1369761798⟩
private theorem cv1289 : Covers (1289^3) r1289.rs := r1289.cover (by unfold RootData.ok r1289; norm_num)
private theorem cover : Covers (52849^3) roots:=by
  rw [show roots=compose (41^3) (1289^3) r41.rs r1289.rs by decide +kernel,show 52849^3=41^3*1289^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv41 cv1289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52849 12149409 23240962636017=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52849 12149409 35642952808069=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52849 12149409 54577109329432=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52849 12149409 4306806114654=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 52849 12149409 111965192107980=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 52849 12149409 124367182280032=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 52849 12149409 143301338801395=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 52849 12149409 93031035586617=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 52849 12149409 45047757829575=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 52849 12149409 57449748001627=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 52849 12149409 76383904522990=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 52849 12149409 26113601308212=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 52849 12149409 90158396914422=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 52849 12149409 102560387086474=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 52849 12149409 121494543607837=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 52849 12149409 71224240393059=false := by decide +kernel
theorem low52849 : SquareGoal 52849:=by
  apply via_roots (ps:=mods) (T:=12149409) (by decide) (by decide) (by decide) cover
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
