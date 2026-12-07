import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[64079987388755,79148072083406,60383649867440,82844409604721]
private def r52321 : RootData:=⟨52321,64079987388755⟩
private theorem cv52321 : Covers (52321^3) r52321.rs := r52321.cover (by unfold RootData.ok r52321; norm_num)
private theorem cover : Covers (52321^3) roots:=by
  rw [show roots=r52321.rs by decide +kernel]
  exact cv52321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52321 11967792 64079987388755=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52321 11967792 79148072083406=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52321 11967792 60383649867440=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52321 11967792 82844409604721=false := by decide +kernel
theorem low52321 : SquareGoal 52321:=by
  apply via_roots (ps:=mods) (T:=11967792) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
