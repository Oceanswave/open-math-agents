import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[8929456240874,48751829548196,40835694216955,16845591572115,6263250633741,46085623941063,38169488609822,14179385964982,5960185942918,45782559250240,37866423918999,13876321274159,9232520931697,49054894239019,41138758907778,17148656262938]
private def r73 : RootData:=⟨73,91625⟩
private theorem cv73 : Covers (73^3) r73.rs := r73.cover (by unfold RootData.ok r73; norm_num)
private def r521 : RootData:=⟨521,7970573⟩
private theorem cv521 : Covers (521^3) r521.rs := r521.cover (by unfold RootData.ok r521; norm_num)
private theorem cover : Covers (38033^3) roots:=by
  rw [show roots=compose (73^3) (521^3) r73.rs r521.rs by decide +kernel,show 38033^3=73^3*521^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv73 cv521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38033 7417215 8929456240874=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38033 7417215 48751829548196=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38033 7417215 40835694216955=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38033 7417215 16845591572115=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 38033 7417215 6263250633741=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 38033 7417215 46085623941063=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 38033 7417215 38169488609822=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 38033 7417215 14179385964982=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 38033 7417215 5960185942918=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 38033 7417215 45782559250240=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 38033 7417215 37866423918999=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 38033 7417215 13876321274159=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 38033 7417215 9232520931697=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 38033 7417215 49054894239019=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 38033 7417215 41138758907778=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 38033 7417215 17148656262938=false := by decide +kernel
theorem low38033 : SquareGoal 38033:=by
  apply via_roots (ps:=mods) (T:=7417215) (by decide) (by decide) (by decide) cover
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
