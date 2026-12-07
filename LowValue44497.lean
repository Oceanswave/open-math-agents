import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[4498295070340,83605008881133,70199606043082,17903697908391]
private def r44497 : RootData:=⟨44497,4498295070340⟩
private theorem cv44497 : Covers (44497^3) r44497.rs := r44497.cover (by unfold RootData.ok r44497; norm_num)
private theorem cover : Covers (44497^3) roots:=by
  rw [show roots=r44497.rs by decide +kernel]
  exact cv44497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44497 9386336 4498295070340=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44497 9386336 83605008881133=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44497 9386336 70199606043082=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44497 9386336 17903697908391=false := by decide +kernel
theorem low44497 : SquareGoal 44497:=by
  apply via_roots (ps:=mods) (T:=9386336) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
