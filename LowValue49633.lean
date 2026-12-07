import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36483487346221,85784166572916,105376253615265,16891400303872]
private def r49633 : RootData:=⟨49633,36483487346221⟩
private theorem cv49633 : Covers (49633^3) r49633.rs := r49633.cover (by unfold RootData.ok r49633; norm_num)
private theorem cover : Covers (49633^3) roots:=by
  rw [show roots=r49633.rs by decide +kernel]
  exact cv49633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49633 11057470 36483487346221=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49633 11057470 85784166572916=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49633 11057470 105376253615265=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49633 11057470 16891400303872=false := by decide +kernel
theorem low49633 : SquareGoal 49633:=by
  apply via_roots (ps:=mods) (T:=11057470) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
