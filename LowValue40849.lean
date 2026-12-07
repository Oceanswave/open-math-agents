import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[47038089652265,21124218427784,9709432219671,58452875860378]
private def r40849 : RootData:=⟨40849,47038089652265⟩
private theorem cv40849 : Covers (40849^3) r40849.rs := r40849.cover (by unfold RootData.ok r40849; norm_num)
private theorem cover : Covers (40849^3) roots:=by
  rw [show roots=r40849.rs by decide +kernel]
  exact cv40849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40849 8256046 47038089652265=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40849 8256046 21124218427784=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40849 8256046 9709432219671=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40849 8256046 58452875860378=false := by decide +kernel
theorem low40849 : SquareGoal 40849:=by
  apply via_roots (ps:=mods) (T:=8256046) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
