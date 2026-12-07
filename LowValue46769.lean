import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[77647406171971,24652268402638,50301263951600,51998410623009]
private def r46769 : RootData:=⟨46769,77647406171971⟩
private theorem cv46769 : Covers (46769^3) r46769.rs := r46769.cover (by unfold RootData.ok r46769; norm_num)
private theorem cover : Covers (46769^3) roots:=by
  rw [show roots=r46769.rs by decide +kernel]
  exact cv46769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46769 10114330 77647406171971=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46769 10114330 24652268402638=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46769 10114330 50301263951600=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46769 10114330 51998410623009=false := by decide +kernel
theorem low46769 : SquareGoal 46769:=by
  apply via_roots (ps:=mods) (T:=10114330) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
