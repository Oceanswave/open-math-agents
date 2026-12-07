import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1858742033481,53504231075416,33476073771272,21886899337625]
private def r38113 : RootData:=⟨38113,1858742033481⟩
private theorem cv38113 : Covers (38113^3) r38113.rs := r38113.cover (by unfold RootData.ok r38113; norm_num)
private theorem cover : Covers (38113^3) roots:=by
  rw [show roots=r38113.rs by decide +kernel]
  exact cv38113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38113 7440629 1858742033481=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38113 7440629 53504231075416=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38113 7440629 33476073771272=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38113 7440629 21886899337625=false := by decide +kernel
theorem low38113 : SquareGoal 38113:=by
  apply via_roots (ps:=mods) (T:=7440629) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
