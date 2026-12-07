import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24091934087317,11302233266220,20769953496315,14624213857222]
private def r32833 : RootData:=⟨32833,24091934087317⟩
private theorem cv32833 : Covers (32833^3) r32833.rs := r32833.cover (by unfold RootData.ok r32833; norm_num)
private theorem cover : Covers (32833^3) roots:=by
  rw [show roots=r32833.rs by decide +kernel]
  exact cv32833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32833 5949299 24091934087317=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32833 5949299 11302233266220=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32833 5949299 20769953496315=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32833 5949299 14624213857222=false := by decide +kernel
theorem low32833 : SquareGoal 32833:=by
  apply via_roots (ps:=mods) (T:=5949299) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
