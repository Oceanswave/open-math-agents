import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[41794224324517,31119914439916,11134668727764,61779470036669]
private def r41777 : RootData:=⟨41777,41794224324517⟩
private theorem cv41777 : Covers (41777^3) r41777.rs := r41777.cover (by unfold RootData.ok r41777; norm_num)
private theorem cover : Covers (41777^3) roots:=by
  rw [show roots=r41777.rs by decide +kernel]
  exact cv41777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41777 8538977 41794224324517=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41777 8538977 31119914439916=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41777 8538977 11134668727764=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41777 8538977 61779470036669=false := by decide +kernel
theorem low41777 : SquareGoal 41777:=by
  apply via_roots (ps:=mods) (T:=8538977) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
