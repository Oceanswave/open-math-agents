import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[42604903915376,26280801111281,49943133238043,18942571788614]
private def r40993 : RootData:=⟨40993,42604903915376⟩
private theorem cv40993 : Covers (40993^3) r40993.rs := r40993.cover (by unfold RootData.ok r40993; norm_num)
private theorem cover : Covers (40993^3) roots:=by
  rw [show roots=r40993.rs by decide +kernel]
  exact cv40993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40993 8299741 42604903915376=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40993 8299741 26280801111281=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40993 8299741 49943133238043=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40993 8299741 18942571788614=false := by decide +kernel
theorem low40993 : SquareGoal 40993:=by
  apply via_roots (ps:=mods) (T:=8299741) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
