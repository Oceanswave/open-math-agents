import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[63745126299217,9085269294864,13387978837959,59442416756122]
private def r41761 : RootData:=⟨41761,63745126299217⟩
private theorem cv41761 : Covers (41761^3) r41761.rs := r41761.cover (by unfold RootData.ok r41761; norm_num)
private theorem cover : Covers (41761^3) roots:=by
  rw [show roots=r41761.rs by decide +kernel]
  exact cv41761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41761 8534072 63745126299217=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41761 8534072 9085269294864=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41761 8534072 13387978837959=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41761 8534072 59442416756122=false := by decide +kernel
theorem low41761 : SquareGoal 41761:=by
  apply via_roots (ps:=mods) (T:=8534072) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
