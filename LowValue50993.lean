import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[13423776356933,119172610139724,11651356318650,120945030178007]
private def r50993 : RootData:=⟨50993,13423776356933⟩
private theorem cv50993 : Covers (50993^3) r50993.rs := r50993.cover (by unfold RootData.ok r50993; norm_num)
private theorem cover : Covers (50993^3) roots:=by
  rw [show roots=r50993.rs by decide +kernel]
  exact cv50993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50993 11515050 13423776356933=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50993 11515050 119172610139724=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50993 11515050 11651356318650=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50993 11515050 120945030178007=false := by decide +kernel
theorem low50993 : SquareGoal 50993:=by
  apply via_roots (ps:=mods) (T:=11515050) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
