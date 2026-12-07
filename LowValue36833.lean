import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[44480746248019,5489475773518,17558225130916,32411996890621]
private def r36833 : RootData:=⟨36833,44480746248019⟩
private theorem cv36833 : Covers (36833^3) r36833.rs := r36833.cover (by unfold RootData.ok r36833; norm_num)
private theorem cover : Covers (36833^3) roots:=by
  rw [show roots=r36833.rs by decide +kernel]
  exact cv36833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36833 7068961 44480746248019=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36833 7068961 5489475773518=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36833 7068961 17558225130916=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36833 7068961 32411996890621=false := by decide +kernel
theorem low36833 : SquareGoal 36833:=by
  apply via_roots (ps:=mods) (T:=7068961) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
