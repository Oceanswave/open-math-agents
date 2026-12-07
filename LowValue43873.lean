import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[35875408473015,49313785611614,7934465125872,77254728958757,35134725368003,48573102506602,7193782020860,76514045853745,62777487743741,76215864882340,34836544396598,19708297249866,8232646097277,21671023235876,64740213729751,49611966583019]
private def r73 : RootData:=⟨73,91625⟩
private theorem cv73 : Covers (73^3) r73.rs := r73.cover (by unfold RootData.ok r73; norm_num)
private def r601 : RootData:=⟨601,35876153⟩
private theorem cv601 : Covers (601^3) r601.rs := r601.cover (by unfold RootData.ok r601; norm_num)
private theorem cover : Covers (43873^3) roots:=by
  rw [show roots=compose (73^3) (601^3) r73.rs r601.rs by decide +kernel,show 43873^3=73^3*601^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv73 cv601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43873 9189587 35875408473015=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43873 9189587 49313785611614=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43873 9189587 7934465125872=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43873 9189587 77254728958757=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 43873 9189587 35134725368003=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 43873 9189587 48573102506602=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 43873 9189587 7193782020860=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 43873 9189587 76514045853745=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 43873 9189587 62777487743741=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 43873 9189587 76215864882340=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 43873 9189587 34836544396598=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 43873 9189587 19708297249866=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 43873 9189587 8232646097277=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 43873 9189587 21671023235876=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 43873 9189587 64740213729751=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 43873 9189587 49611966583019=false := by decide +kernel
theorem low43873 : SquareGoal 43873:=by
  apply via_roots (ps:=mods) (T:=9189587) (by decide) (by decide) (by decide) cover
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
