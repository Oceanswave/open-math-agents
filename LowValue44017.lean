import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[76770178240554,8512595912359,72812378337641,12470395815272]
private def r44017 : RootData:=⟨44017,76770178240554⟩
private theorem cv44017 : Covers (44017^3) r44017.rs := r44017.cover (by unfold RootData.ok r44017; norm_num)
private theorem cover : Covers (44017^3) roots:=by
  rw [show roots=r44017.rs by decide +kernel]
  exact cv44017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44017 9234867 76770178240554=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44017 9234867 8512595912359=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44017 9234867 72812378337641=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44017 9234867 12470395815272=false := by decide +kernel
theorem low44017 : SquareGoal 44017:=by
  apply via_roots (ps:=mods) (T:=9234867) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
