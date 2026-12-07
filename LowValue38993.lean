import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[50219794041857,9067270690800,22764517919783,36522546812874]
private def r38993 : RootData:=⟨38993,50219794041857⟩
private theorem cv38993 : Covers (38993^3) r38993.rs := r38993.cover (by unfold RootData.ok r38993; norm_num)
private theorem cover : Covers (38993^3) roots:=by
  rw [show roots=r38993.rs by decide +kernel]
  exact cv38993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38993 7699809 50219794041857=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38993 7699809 9067270690800=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38993 7699809 22764517919783=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38993 7699809 36522546812874=false := by decide +kernel
theorem low38993 : SquareGoal 38993:=by
  apply via_roots (ps:=mods) (T:=7699809) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
