import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[2773211189367,50117411623786,16140639209775,36749983603378]
private def r37537 : RootData:=⟨37537,2773211189367⟩
private theorem cv37537 : Covers (37537^3) r37537.rs := r37537.cover (by unfold RootData.ok r37537; norm_num)
private theorem cover : Covers (37537^3) roots:=by
  rw [show roots=r37537.rs by decide +kernel]
  exact cv37537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37537 7272593 2773211189367=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37537 7272593 50117411623786=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37537 7272593 16140639209775=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37537 7272593 36749983603378=false := by decide +kernel
theorem low37537 : SquareGoal 37537:=by
  apply via_roots (ps:=mods) (T:=7272593) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
