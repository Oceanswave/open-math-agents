import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[21520061965060,20802403696989,20922639124620,21399826537429]
private def r34849 : RootData:=⟨34849,21520061965060⟩
private theorem cv34849 : Covers (34849^3) r34849.rs := r34849.cover (by unfold RootData.ok r34849; norm_num)
private theorem cover : Covers (34849^3) roots:=by
  rw [show roots=r34849.rs by decide +kernel]
  exact cv34849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34849 6505571 21520061965060=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34849 6505571 20802403696989=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34849 6505571 20922639124620=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34849 6505571 21399826537429=false := by decide +kernel
theorem low34849 : SquareGoal 34849:=by
  apply via_roots (ps:=mods) (T:=6505571) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
