import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[5508345936399,156343548285074,78696203731260,83155690490213]
private def r54497 : RootData:=⟨54497,5508345936399⟩
private theorem cv54497 : Covers (54497^3) r54497.rs := r54497.cover (by unfold RootData.ok r54497; norm_num)
private theorem cover : Covers (54497^3) roots:=by
  rw [show roots=r54497.rs by decide +kernel]
  exact cv54497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54497 12722102 5508345936399=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54497 12722102 156343548285074=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54497 12722102 78696203731260=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54497 12722102 83155690490213=false := by decide +kernel
theorem low54497 : SquareGoal 54497:=by
  apply via_roots (ps:=mods) (T:=12722102) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
