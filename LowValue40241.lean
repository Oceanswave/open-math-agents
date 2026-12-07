import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[32362019186891,32801764530630,19903070033645,45260713683876]
private def r40241 : RootData:=⟨40241,32362019186891⟩
private theorem cv40241 : Covers (40241^3) r40241.rs := r40241.cover (by unfold RootData.ok r40241; norm_num)
private theorem cover : Covers (40241^3) roots:=by
  rw [show roots=r40241.rs by decide +kernel]
  exact cv40241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40241 8072408 32362019186891=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40241 8072408 32801764530630=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40241 8072408 19903070033645=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40241 8072408 45260713683876=false := by decide +kernel
theorem low40241 : SquareGoal 40241:=by
  apply via_roots (ps:=mods) (T:=8072408) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
