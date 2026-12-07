import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[41596663591390,27127846432291,31735339384817,36989170638864]
private def r40961 : RootData:=⟨40961,41596663591390⟩
private theorem cv40961 : Covers (40961^3) r40961.rs := r40961.cover (by unfold RootData.ok r40961; norm_num)
private theorem cover : Covers (40961^3) roots:=by
  rw [show roots=r40961.rs by decide +kernel]
  exact cv40961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40961 8290024 41596663591390=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40961 8290024 27127846432291=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40961 8290024 31735339384817=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40961 8290024 36989170638864=false := by decide +kernel
theorem low40961 : SquareGoal 40961:=by
  apply via_roots (ps:=mods) (T:=8290024) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
