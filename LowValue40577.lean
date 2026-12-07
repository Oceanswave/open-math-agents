import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[5376897287406,61432846292627,4215122300425,62594621279608]
private def r40577 : RootData:=⟨40577,5376897287406⟩
private theorem cv40577 : Covers (40577^3) r40577.rs := r40577.cover (by unfold RootData.ok r40577; norm_num)
private theorem cover : Covers (40577^3) roots:=by
  rw [show roots=r40577.rs by decide +kernel]
  exact cv40577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40577 8173722 5376897287406=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40577 8173722 61432846292627=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40577 8173722 4215122300425=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40577 8173722 62594621279608=false := by decide +kernel
theorem low40577 : SquareGoal 40577:=by
  apply via_roots (ps:=mods) (T:=8173722) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
