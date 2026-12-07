import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[48691042204034,55510155090159,57731647784585,46469549509608]
private def r47057 : RootData:=⟨47057,48691042204034⟩
private theorem cv47057 : Covers (47057^3) r47057.rs := r47057.cover (by unfold RootData.ok r47057; norm_num)
private theorem cover : Covers (47057^3) roots:=by
  rw [show roots=r47057.rs by decide +kernel]
  exact cv47057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47057 10207898 48691042204034=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47057 10207898 55510155090159=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47057 10207898 57731647784585=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47057 10207898 46469549509608=false := by decide +kernel
theorem low47057 : SquareGoal 47057:=by
  apply via_roots (ps:=mods) (T:=10207898) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
