import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[2410832808584,48476627015609,20181350167960,30706109656233]
private def r37057 : RootData:=⟨37057,2410832808584⟩
private theorem cv37057 : Covers (37057^3) r37057.rs := r37057.cover (by unfold RootData.ok r37057; norm_num)
private theorem cover : Covers (37057^3) roots:=by
  rw [show roots=r37057.rs by decide +kernel]
  exact cv37057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37057 7133544 2410832808584=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37057 7133544 48476627015609=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37057 7133544 20181350167960=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37057 7133544 30706109656233=false := by decide +kernel
theorem low37057 : SquareGoal 37057:=by
  apply via_roots (ps:=mods) (T:=7133544) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
