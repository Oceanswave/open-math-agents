import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[546329111456,41951258740817,4065765816487,38431822035786]
private def r34897 : RootData:=⟨34897,546329111456⟩
private theorem cv34897 : Covers (34897^3) r34897.rs := r34897.cover (by unfold RootData.ok r34897; norm_num)
private theorem cover : Covers (34897^3) roots:=by
  rw [show roots=r34897.rs by decide +kernel]
  exact cv34897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34897 6519017 546329111456=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34897 6519017 41951258740817=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34897 6519017 4065765816487=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34897 6519017 38431822035786=false := by decide +kernel
theorem low34897 : SquareGoal 34897:=by
  apply via_roots (ps:=mods) (T:=6519017) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
