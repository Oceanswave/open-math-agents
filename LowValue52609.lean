import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[58524125246238,87082166056291,109009765691149,36596525611380]
private def r52609 : RootData:=⟨52609,58524125246238⟩
private theorem cv52609 : Covers (52609^3) r52609.rs := r52609.cover (by unfold RootData.ok r52609; norm_num)
private theorem cover : Covers (52609^3) roots:=by
  rw [show roots=r52609.rs by decide +kernel]
  exact cv52609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52609 12066743 58524125246238=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52609 12066743 87082166056291=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52609 12066743 109009765691149=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52609 12066743 36596525611380=false := by decide +kernel
theorem low52609 : SquareGoal 52609:=by
  apply via_roots (ps:=mods) (T:=12066743) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
