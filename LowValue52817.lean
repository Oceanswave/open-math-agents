import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[118839142098047,28501035524466,46485782502214,100854395120299]
private def r52817 : RootData:=⟨52817,118839142098047⟩
private theorem cv52817 : Covers (52817^3) r52817.rs := r52817.cover (by unfold RootData.ok r52817; norm_num)
private theorem cover : Covers (52817^3) roots:=by
  rw [show roots=r52817.rs by decide +kernel]
  exact cv52817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52817 12138376 118839142098047=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52817 12138376 28501035524466=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52817 12138376 46485782502214=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52817 12138376 100854395120299=false := by decide +kernel
theorem low52817 : SquareGoal 52817:=by
  apply via_roots (ps:=mods) (T:=12138376) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
