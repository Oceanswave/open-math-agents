import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12663253907793,106439496159808,86785092325336,32317657742265]
private def r49201 : RootData:=⟨49201,12663253907793⟩
private theorem cv49201 : Covers (49201^3) r49201.rs := r49201.cover (by unfold RootData.ok r49201; norm_num)
private theorem cover : Covers (49201^3) roots:=by
  rw [show roots=r49201.rs by decide +kernel]
  exact cv49201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49201 10913420 12663253907793=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49201 10913420 106439496159808=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49201 10913420 86785092325336=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49201 10913420 32317657742265=false := by decide +kernel
theorem low49201 : SquareGoal 49201:=by
  apply via_roots (ps:=mods) (T:=10913420) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
