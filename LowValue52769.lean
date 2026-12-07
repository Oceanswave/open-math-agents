import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[145079099972738,1859735099871,75637732207719,71301102864890]
private def r52769 : RootData:=⟨52769,145079099972738⟩
private theorem cv52769 : Covers (52769^3) r52769.rs := r52769.cover (by unfold RootData.ok r52769; norm_num)
private theorem cover : Covers (52769^3) roots:=by
  rw [show roots=r52769.rs by decide +kernel]
  exact cv52769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52769 12121832 145079099972738=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52769 12121832 1859735099871=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52769 12121832 75637732207719=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52769 12121832 71301102864890=false := by decide +kernel
theorem low52769 : SquareGoal 52769:=by
  apply via_roots (ps:=mods) (T:=12121832) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
