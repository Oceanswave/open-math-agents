import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[30035164986110,116103172759107,53070151305900,93068186439317]
private def r52673 : RootData:=⟨52673,30035164986110⟩
private theorem cv52673 : Covers (52673^3) r52673.rs := r52673.cover (by unfold RootData.ok r52673; norm_num)
private theorem cover : Covers (52673^3) roots:=by
  rw [show roots=r52673.rs by decide +kernel]
  exact cv52673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52673 12088769 30035164986110=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52673 12088769 116103172759107=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52673 12088769 53070151305900=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52673 12088769 93068186439317=false := by decide +kernel
theorem low52673 : SquareGoal 52673:=by
  apply via_roots (ps:=mods) (T:=12088769) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
