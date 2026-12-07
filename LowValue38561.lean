import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[38201427671280,19136879081201,18511136483751,38827170268730]
private def r38561 : RootData:=⟨38561,38201427671280⟩
private theorem cv38561 : Covers (38561^3) r38561.rs := r38561.cover (by unfold RootData.ok r38561; norm_num)
private theorem cover : Covers (38561^3) roots:=by
  rw [show roots=r38561.rs by decide +kernel]
  exact cv38561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38561 7572206 38201427671280=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38561 7572206 19136879081201=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38561 7572206 18511136483751=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38561 7572206 38827170268730=false := by decide +kernel
theorem low38561 : SquareGoal 38561:=by
  apply via_roots (ps:=mods) (T:=7572206) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
