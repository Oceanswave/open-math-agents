import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[26664305960851,38884489201511,14934172492312,50614622670050,32780226039642,45000409280302,21050092571103,56730542748841,14693505556022,26913688796682,2963372087483,38643822265221,44751026444471,56971209685131,33020892975932,68701343153670]
private def r73 : RootData:=⟨73,91625⟩
private theorem cv73 : Covers (73^3) r73.rs := r73.cover (by unfold RootData.ok r73; norm_num)
private def r569 : RootData:=⟨569,117638182⟩
private theorem cv569 : Covers (569^3) r569.rs := r569.cover (by unfold RootData.ok r569; norm_num)
private theorem cover : Covers (41537^3) roots:=by
  rw [show roots=compose (73^3) (569^3) r73.rs r569.rs by decide +kernel,show 41537^3=73^3*569^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv73 cv569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41537 8465501 26664305960851=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41537 8465501 38884489201511=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41537 8465501 14934172492312=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41537 8465501 50614622670050=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 41537 8465501 32780226039642=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 41537 8465501 45000409280302=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 41537 8465501 21050092571103=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 41537 8465501 56730542748841=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 41537 8465501 14693505556022=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 41537 8465501 26913688796682=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 41537 8465501 2963372087483=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 41537 8465501 38643822265221=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 41537 8465501 44751026444471=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 41537 8465501 56971209685131=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 41537 8465501 33020892975932=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 41537 8465501 68701343153670=false := by decide +kernel
theorem low41537 : SquareGoal 41537:=by
  apply via_roots (ps:=mods) (T:=8465501) (by decide) (by decide) (by decide) cover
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
