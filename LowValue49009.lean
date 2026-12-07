import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17676737719464,100037101188265,61869864696248,55843974211481]
private def r49009 : RootData:=⟨49009,17676737719464⟩
private theorem cv49009 : Covers (49009^3) r49009.rs := r49009.cover (by unfold RootData.ok r49009; norm_num)
private theorem cover : Covers (49009^3) roots:=by
  rw [show roots=r49009.rs by decide +kernel]
  exact cv49009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49009 10849600 17676737719464=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49009 10849600 100037101188265=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49009 10849600 61869864696248=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49009 10849600 55843974211481=false := by decide +kernel
theorem low49009 : SquareGoal 49009:=by
  apply via_roots (ps:=mods) (T:=10849600) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
