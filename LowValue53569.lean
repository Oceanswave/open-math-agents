import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[42739042054787,110984583164222,27824156826455,125899468392554]
private def r53569 : RootData:=⟨53569,42739042054787⟩
private theorem cv53569 : Covers (53569^3) r53569.rs := r53569.cover (by unfold RootData.ok r53569; norm_num)
private theorem cover : Covers (53569^3) roots:=by
  rw [show roots=r53569.rs by decide +kernel]
  exact cv53569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53569 12398533 42739042054787=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53569 12398533 110984583164222=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53569 12398533 27824156826455=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53569 12398533 125899468392554=false := by decide +kernel
theorem low53569 : SquareGoal 53569:=by
  apply via_roots (ps:=mods) (T:=12398533) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
