import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[19337215678046,145526856349491,124149525820672,40714546206865]
private def r54833 : RootData:=⟨54833,19337215678046⟩
private theorem cv54833 : Covers (54833^3) r54833.rs := r54833.cover (by unfold RootData.ok r54833; norm_num)
private theorem cover : Covers (54833^3) roots:=by
  rw [show roots=r54833.rs by decide +kernel]
  exact cv54833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54833 12839940 19337215678046=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54833 12839940 145526856349491=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54833 12839940 124149525820672=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54833 12839940 40714546206865=false := by decide +kernel
theorem low54833 : SquareGoal 54833:=by
  apply via_roots (ps:=mods) (T:=12839940) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
