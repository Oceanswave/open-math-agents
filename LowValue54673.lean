import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14862056814968,148563026504249,7805594828062,155619488491155]
private def r54673 : RootData:=⟨54673,14862056814968⟩
private theorem cv54673 : Covers (54673^3) r54673.rs := r54673.cover (by unfold RootData.ok r54673; norm_num)
private theorem cover : Covers (54673^3) roots:=by
  rw [show roots=r54673.rs by decide +kernel]
  exact cv54673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54673 12783782 14862056814968=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54673 12783782 148563026504249=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54673 12783782 7805594828062=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54673 12783782 155619488491155=false := by decide +kernel
theorem low54673 : SquareGoal 54673:=by
  apply via_roots (ps:=mods) (T:=12783782) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
