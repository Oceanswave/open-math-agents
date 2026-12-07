import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[38258323448263,127039086431578,112224519772176,53072890107665]
private def r54881 : RootData:=⟨54881,38258323448263⟩
private theorem cv54881 : Covers (54881^3) r54881.rs := r54881.cover (by unfold RootData.ok r54881; norm_num)
private theorem cover : Covers (54881^3) roots:=by
  rw [show roots=r54881.rs by decide +kernel]
  exact cv54881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54881 12856804 38258323448263=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54881 12856804 127039086431578=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54881 12856804 112224519772176=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54881 12856804 53072890107665=false := by decide +kernel
theorem low54881 : SquareGoal 54881:=by
  apply via_roots (ps:=mods) (T:=12856804) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
