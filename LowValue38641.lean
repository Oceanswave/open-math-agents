import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[5714978428297,43760473088524,406855738815,49068595778006,13935442720197,51980937380424,8627320030715,57289060069906,43834445701879,24184024553385,38526323012397,29492147242867,33511891255336,13861470106842,28203768565854,19169592796324]
private def r17 : RootData:=⟨17,4514⟩
private theorem cv17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r2273 : RootData:=⟨2273,7627505635⟩
private theorem cv2273 : Covers (2273^3) r2273.rs := r2273.cover (by unfold RootData.ok r2273; norm_num)
private theorem cover : Covers (38641^3) roots:=by
  rw [show roots=compose (17^3) (2273^3) r17.rs r2273.rs by decide +kernel,show 38641^3=17^3*2273^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv17 cv2273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38641 7595782 5714978428297=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38641 7595782 43760473088524=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38641 7595782 406855738815=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38641 7595782 49068595778006=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 38641 7595782 13935442720197=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 38641 7595782 51980937380424=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 38641 7595782 8627320030715=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 38641 7595782 57289060069906=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 38641 7595782 43834445701879=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 38641 7595782 24184024553385=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 38641 7595782 38526323012397=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 38641 7595782 29492147242867=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 38641 7595782 33511891255336=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 38641 7595782 13861470106842=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 38641 7595782 28203768565854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 38641 7595782 19169592796324=false := by decide +kernel
theorem low38641 : SquareGoal 38641:=by
  apply via_roots (ps:=mods) (T:=7595782) (by decide) (by decide) (by decide) cover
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
