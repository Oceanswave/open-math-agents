import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[35738421777628,35843509886133,20792021814807,50789909848954]
private def r41521 : RootData:=⟨41521,35738421777628⟩
private theorem cv41521 : Covers (41521^3) r41521.rs := r41521.cover (by unfold RootData.ok r41521; norm_num)
private theorem cover : Covers (41521^3) roots:=by
  rw [show roots=r41521.rs by decide +kernel]
  exact cv41521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41521 8460610 35738421777628=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41521 8460610 35843509886133=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41521 8460610 20792021814807=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41521 8460610 50789909848954=false := by decide +kernel
theorem low41521 : SquareGoal 41521:=by
  apply via_roots (ps:=mods) (T:=8460610) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
