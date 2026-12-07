import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17208116388084,1139567336108,24357729642118,24364202495675,29234681077493,13166132025517,6010045917926,6016518771483,14563849902084,28869549263709,21713463156118,21719936009675,1504699149892,15810398511517,8654312403926,8660785257483]
private def r41 : RootData:=⟨41,22629⟩
private theorem cv41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r761 : RootData:=⟨761,111519358⟩
private theorem cv761 : Covers (761^3) r761.rs := r761.cover (by unfold RootData.ok r761; norm_num)
private theorem cover : Covers (31201^3) roots:=by
  rw [show roots=compose (41^3) (761^3) r41.rs r761.rs by decide +kernel,show 31201^3=41^3*761^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv41 cv761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31201 5511283 17208116388084=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31201 5511283 1139567336108=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31201 5511283 24357729642118=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31201 5511283 24364202495675=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 31201 5511283 29234681077493=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 31201 5511283 13166132025517=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 31201 5511283 6010045917926=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 31201 5511283 6016518771483=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 31201 5511283 14563849902084=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 31201 5511283 28869549263709=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 31201 5511283 21713463156118=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 31201 5511283 21719936009675=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 31201 5511283 1504699149892=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 31201 5511283 15810398511517=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 31201 5511283 8654312403926=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 31201 5511283 8660785257483=false := by decide +kernel
theorem low31201 : SquareGoal 31201:=by
  apply via_roots (ps:=mods) (T:=5511283) (by decide) (by decide) (by decide) cover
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
