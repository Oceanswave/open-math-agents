import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[33098087318150,92149576067787,123871013358629,1376650027308]
private def r50033 : RootData:=⟨50033,33098087318150⟩
private theorem cv50033 : Covers (50033^3) r50033.rs := r50033.cover (by unfold RootData.ok r50033; norm_num)
private theorem cover : Covers (50033^3) roots:=by
  rw [show roots=r50033.rs by decide +kernel]
  exact cv50033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50033 11191410 33098087318150=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50033 11191410 92149576067787=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50033 11191410 123871013358629=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50033 11191410 1376650027308=false := by decide +kernel
theorem low50033 : SquareGoal 50033:=by
  apply via_roots (ps:=mods) (T:=11191410) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
