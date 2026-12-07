import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[551761302094,71527829330019,69292318125854,2787272506259]
private def r41617 : RootData:=⟨41617,551761302094⟩
private theorem cv41617 : Covers (41617^3) r41617.rs := r41617.cover (by unfold RootData.ok r41617; norm_num)
private theorem cover : Covers (41617^3) roots:=by
  rw [show roots=r41617.rs by decide +kernel]
  exact cv41617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41617 8489970 551761302094=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41617 8489970 71527829330019=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41617 8489970 69292318125854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41617 8489970 2787272506259=false := by decide +kernel
theorem low41617 : SquareGoal 41617:=by
  apply via_roots (ps:=mods) (T:=8489970) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
