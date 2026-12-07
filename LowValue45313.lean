import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[38695335533338,19595218802255,74346049355839,76984236459051,73444512677042,54344395945959,16055495020246,18693682123458,82001877342953,62901760611870,24612859686157,27251046789369,30137970867427,11037854136344,65788684689928,68426871793140]
private def r113 : RootData:=⟨113,823562⟩
private theorem cv113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
private def r401 : RootData:=⟨401,37850836⟩
private theorem cv401 : Covers (401^3) r401.rs := r401.cover (by unfold RootData.ok r401; norm_num)
private theorem cover : Covers (45313^3) roots:=by
  rw [show roots=compose (113^3) (401^3) r113.rs r401.rs by decide +kernel,show 45313^3=113^3*401^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv113 cv401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45313 9645710 38695335533338=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45313 9645710 19595218802255=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45313 9645710 74346049355839=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45313 9645710 76984236459051=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 45313 9645710 73444512677042=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 45313 9645710 54344395945959=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 45313 9645710 16055495020246=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 45313 9645710 18693682123458=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 45313 9645710 82001877342953=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 45313 9645710 62901760611870=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 45313 9645710 24612859686157=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 45313 9645710 27251046789369=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 45313 9645710 30137970867427=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 45313 9645710 11037854136344=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 45313 9645710 65788684689928=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 45313 9645710 68426871793140=false := by decide +kernel
theorem low45313 : SquareGoal 45313:=by
  apply via_roots (ps:=mods) (T:=9645710) (by decide) (by decide) (by decide) cover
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
