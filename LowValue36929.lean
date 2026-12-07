import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[23036200189529,27325762003560,6999357529768,43362604663321]
private def r36929 : RootData:=⟨36929,23036200189529⟩
private theorem cv36929 : Covers (36929^3) r36929.rs := r36929.cover (by unfold RootData.ok r36929; norm_num)
private theorem cover : Covers (36929^3) roots:=by
  rw [show roots=r36929.rs by decide +kernel]
  exact cv36929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36929 7096616 23036200189529=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36929 7096616 27325762003560=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36929 7096616 6999357529768=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36929 7096616 43362604663321=false := by decide +kernel
theorem low36929 : SquareGoal 36929:=by
  apply via_roots (ps:=mods) (T:=7096616) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
