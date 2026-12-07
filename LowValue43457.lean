import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[65495160750063,16573855214930,79462705626097,2606310338896]
private def r43457 : RootData:=⟨43457,65495160750063⟩
private theorem cv43457 : Covers (43457^3) r43457.rs := r43457.cover (by unfold RootData.ok r43457; norm_num)
private theorem cover : Covers (43457^3) roots:=by
  rw [show roots=r43457.rs by decide +kernel]
  exact cv43457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43457 9059195 65495160750063=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43457 9059195 16573855214930=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43457 9059195 79462705626097=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43457 9059195 2606310338896=false := by decide +kernel
theorem low43457 : SquareGoal 43457:=by
  apply via_roots (ps:=mods) (T:=9059195) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
