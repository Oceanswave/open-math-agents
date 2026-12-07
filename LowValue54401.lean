import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[46184743390015,114813318853186,77760290987110,83237771256091]
private def r54401 : RootData:=⟨54401,46184743390015⟩
private theorem cv54401 : Covers (54401^3) r54401.rs := r54401.cover (by unfold RootData.ok r54401; norm_num)
private theorem cover : Covers (54401^3) roots:=by
  rw [show roots=r54401.rs by decide +kernel]
  exact cv54401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54401 12688501 46184743390015=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54401 12688501 114813318853186=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54401 12688501 77760290987110=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54401 12688501 83237771256091=false := by decide +kernel
theorem low54401 : SquareGoal 54401:=by
  apply via_roots (ps:=mods) (T:=12688501) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
