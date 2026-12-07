import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20269727697588,16004221071377,31581120462316,4692828306649,30345300463584,26079793837373,41656693228312,14768401072645,36798195381132,32532688754921,1760066610899,21221295990193,13816832780040,9551326153829,25128225544768,44589454924062]
private def r17 : RootData:=⟨17,4514⟩
private theorem cv17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r2113 : RootData:=⟨2113,5373482832⟩
private theorem cv2113 : Covers (2113^3) r2113.rs := r2113.cover (by unfold RootData.ok r2113; norm_num)
private theorem cover : Covers (35921^3) roots:=by
  rw [show roots=compose (17^3) (2113^3) r17.rs r2113.rs by decide +kernel,show 35921^3=17^3*2113^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv17 cv2113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35921 6808048 20269727697588=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35921 6808048 16004221071377=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35921 6808048 31581120462316=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35921 6808048 4692828306649=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 35921 6808048 30345300463584=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 35921 6808048 26079793837373=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 35921 6808048 41656693228312=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 35921 6808048 14768401072645=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 35921 6808048 36798195381132=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 35921 6808048 32532688754921=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 35921 6808048 1760066610899=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 35921 6808048 21221295990193=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 35921 6808048 13816832780040=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 35921 6808048 9551326153829=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 35921 6808048 25128225544768=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 35921 6808048 44589454924062=false := by decide +kernel
theorem low35921 : SquareGoal 35921:=by
  apply via_roots (ps:=mods) (T:=6808048) (by decide) (by decide) (by decide) cover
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
