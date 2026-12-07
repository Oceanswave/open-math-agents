import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36410814259524,127445082787837,45315812905720,118540084141641]
private def r54721 : RootData:=⟨54721,36410814259524⟩
private theorem cv54721 : Covers (54721^3) r54721.rs := r54721.cover (by unfold RootData.ok r54721; norm_num)
private theorem cover : Covers (54721^3) roots:=by
  rw [show roots=r54721.rs by decide +kernel]
  exact cv54721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54721 12800620 36410814259524=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54721 12800620 127445082787837=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54721 12800620 45315812905720=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54721 12800620 118540084141641=false := by decide +kernel
theorem low54721 : SquareGoal 54721:=by
  apply via_roots (ps:=mods) (T:=12800620) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
