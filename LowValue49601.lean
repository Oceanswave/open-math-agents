import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[19366163168821,17869847222955,100425483929253,58841843091324,104161469405846,102665153459980,63189473537477,21605832699548,58486930519759,56990614573893,17514934651390,97962610442262,65040702054908,63544386109042,24068706186539,104516381977411]
private def r193 : RootData:=⟨193,1048998⟩
private theorem cv193 : Covers (193^3) r193.rs := r193.cover (by unfold RootData.ok r193; norm_num)
private def r257 : RootData:=⟨257,2786458⟩
private theorem cv257 : Covers (257^3) r257.rs := r257.cover (by unfold RootData.ok r257; norm_num)
private theorem cover : Covers (49601^3) roots:=by
  rw [show roots=compose (193^3) (257^3) r193.rs r257.rs by decide +kernel,show 49601^3=193^3*257^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv193 cv257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49601 11046778 19366163168821=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49601 11046778 17869847222955=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49601 11046778 100425483929253=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49601 11046778 58841843091324=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 49601 11046778 104161469405846=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 49601 11046778 102665153459980=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 49601 11046778 63189473537477=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 49601 11046778 21605832699548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 49601 11046778 58486930519759=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 49601 11046778 56990614573893=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 49601 11046778 17514934651390=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 49601 11046778 97962610442262=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 49601 11046778 65040702054908=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 49601 11046778 63544386109042=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 49601 11046778 24068706186539=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 49601 11046778 104516381977411=false := by decide +kernel
theorem low49601 : SquareGoal 49601:=by
  apply via_roots (ps:=mods) (T:=11046778) (by decide) (by decide) (by decide) cover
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
