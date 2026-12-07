import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[88739431070033,29320617718160,110994487962616,7065560825577]
private def r49057 : RootData:=⟨49057,88739431070033⟩
private theorem cv49057 : Covers (49057^3) r49057.rs := r49057.cover (by unfold RootData.ok r49057; norm_num)
private theorem cover : Covers (49057^3) roots:=by
  rw [show roots=r49057.rs by decide +kernel]
  exact cv49057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49057 10865544 88739431070033=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49057 10865544 29320617718160=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49057 10865544 110994487962616=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49057 10865544 7065560825577=false := by decide +kernel
theorem low49057 : SquareGoal 49057:=by
  apply via_roots (ps:=mods) (T:=10865544) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
