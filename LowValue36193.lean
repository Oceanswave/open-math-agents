import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14281114250984,9052568071018,36311334296907,34432762106152,38357846010039,33129299830073,12977651974905,11099079784150,25011906121152,19783359941186,47042126167075,45163553976320,27627054139871,22398507959905,2246860104737,368287913982]
private def r17 : RootData:=⟨17,4514⟩
private theorem cv17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r2129 : RootData:=⟨2129,8775063953⟩
private theorem cv2129 : Covers (2129^3) r2129.rs := r2129.cover (by unfold RootData.ok r2129; norm_num)
private theorem cover : Covers (36193^3) roots:=by
  rw [show roots=compose (17^3) (2129^3) r17.rs r2129.rs by decide +kernel,show 36193^3=17^3*2129^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv17 cv2129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36193 6885522 14281114250984=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36193 6885522 9052568071018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36193 6885522 36311334296907=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36193 6885522 34432762106152=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 36193 6885522 38357846010039=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 36193 6885522 33129299830073=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 36193 6885522 12977651974905=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 36193 6885522 11099079784150=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 36193 6885522 25011906121152=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 36193 6885522 19783359941186=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 36193 6885522 47042126167075=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 36193 6885522 45163553976320=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 36193 6885522 27627054139871=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 36193 6885522 22398507959905=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 36193 6885522 2246860104737=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 36193 6885522 368287913982=false := by decide +kernel
theorem low36193 : SquareGoal 36193:=by
  apply via_roots (ps:=mods) (T:=6885522) (by decide) (by decide) (by decide) cover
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
