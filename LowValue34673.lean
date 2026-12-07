import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1516160455199,40168307124018,31586529980979,10097937598238]
private def r34673 : RootData:=⟨34673,1516160455199⟩
private theorem cv34673 : Covers (34673^3) r34673.rs := r34673.cover (by unfold RootData.ok r34673; norm_num)
private theorem cover : Covers (34673^3) roots:=by
  rw [show roots=r34673.rs by decide +kernel]
  exact cv34673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34673 6456350 1516160455199=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34673 6456350 40168307124018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34673 6456350 31586529980979=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34673 6456350 10097937598238=false := by decide +kernel
theorem low34673 : SquareGoal 34673:=by
  apply via_roots (ps:=mods) (T:=6456350) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
