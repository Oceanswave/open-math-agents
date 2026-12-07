import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[67049374596541,57359061060420,90971248471910,33437187185051]
private def r49921 : RootData:=⟨49921,67049374596541⟩
private theorem cv49921 : Covers (49921^3) r49921.rs := r49921.cover (by unfold RootData.ok r49921; norm_num)
private theorem cover : Covers (49921^3) roots:=by
  rw [show roots=r49921.rs by decide +kernel]
  exact cv49921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49921 11153852 67049374596541=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49921 11153852 57359061060420=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49921 11153852 90971248471910=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49921 11153852 33437187185051=false := by decide +kernel
theorem low49921 : SquareGoal 49921:=by
  apply via_roots (ps:=mods) (T:=11153852) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
