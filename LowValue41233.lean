import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[47960521376562,22142187819775,54965890568914,15136818627423]
private def r41233 : RootData:=⟨41233,47960521376562⟩
private theorem cv41233 : Covers (41233^3) r41233.rs := r41233.cover (by unfold RootData.ok r41233; norm_num)
private theorem cover : Covers (41233^3) roots:=by
  rw [show roots=r41233.rs by decide +kernel]
  exact cv41233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41233 8372736 47960521376562=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41233 8372736 22142187819775=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41233 8372736 54965890568914=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41233 8372736 15136818627423=false := by decide +kernel
theorem low41233 : SquareGoal 41233:=by
  apply via_roots (ps:=mods) (T:=8372736) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
