import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[6297284475257,91350098980392,74982825613697,22664557841952]
private def r46049 : RootData:=⟨46049,6297284475257⟩
private theorem cv46049 : Covers (46049^3) r46049.rs := r46049.cover (by unfold RootData.ok r46049; norm_num)
private theorem cover : Covers (46049^3) roots:=by
  rw [show roots=r46049.rs by decide +kernel]
  exact cv46049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46049 9881669 6297284475257=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46049 9881669 91350098980392=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46049 9881669 74982825613697=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46049 9881669 22664557841952=false := by decide +kernel
theorem low46049 : SquareGoal 46049:=by
  apply via_roots (ps:=mods) (T:=9881669) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
