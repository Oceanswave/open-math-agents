import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[80963321809496,30968065235561,29228163664366,82703223380691]
private def r48193 : RootData:=⟨48193,80963321809496⟩
private theorem cv48193 : Covers (48193^3) r48193.rs := r48193.cover (by unfold RootData.ok r48193; norm_num)
private theorem cover : Covers (48193^3) roots:=by
  rw [show roots=r48193.rs by decide +kernel]
  exact cv48193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48193 10579763 80963321809496=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48193 10579763 30968065235561=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48193 10579763 29228163664366=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48193 10579763 82703223380691=false := by decide +kernel
theorem low48193 : SquareGoal 48193:=by
  apply via_roots (ps:=mods) (T:=10579763) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
