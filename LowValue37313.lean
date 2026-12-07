import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[38502455323949,13446940899348,37130016597675,14819379625622]
private def r37313 : RootData:=⟨37313,38502455323949⟩
private theorem cv37313 : Covers (37313^3) r37313.rs := r37313.cover (by unfold RootData.ok r37313; norm_num)
private theorem cover : Covers (37313^3) roots:=by
  rw [show roots=r37313.rs by decide +kernel]
  exact cv37313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37313 7207592 38502455323949=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37313 7207592 13446940899348=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37313 7207592 37130016597675=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37313 7207592 14819379625622=false := by decide +kernel
theorem low37313 : SquareGoal 37313:=by
  apply via_roots (ps:=mods) (T:=7207592) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
