import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[59070965549056,90557297594913,139055339858565,10572923285404]
private def r53089 : RootData:=⟨53089,59070965549056⟩
private theorem cv53089 : Covers (53089^3) r53089.rs := r53089.cover (by unfold RootData.ok r53089; norm_num)
private theorem cover : Covers (53089^3) roots:=by
  rw [show roots=r53089.rs by decide +kernel]
  exact cv53089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53089 12232263 59070965549056=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53089 12232263 90557297594913=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53089 12232263 139055339858565=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53089 12232263 10572923285404=false := by decide +kernel
theorem low53089 : SquareGoal 53089:=by
  apply via_roots (ps:=mods) (T:=12232263) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
