import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1092677171032,62223373784761,15159717319581,48156333636212]
private def r39857 : RootData:=⟨39857,1092677171032⟩
private theorem cv39857 : Covers (39857^3) r39857.rs := r39857.cover (by unfold RootData.ok r39857; norm_num)
private theorem cover : Covers (39857^3) roots:=by
  rw [show roots=r39857.rs by decide +kernel]
  exact cv39857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39857 7957138 1092677171032=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39857 7957138 62223373784761=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39857 7957138 15159717319581=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39857 7957138 48156333636212=false := by decide +kernel
theorem low39857 : SquareGoal 39857:=by
  apply via_roots (ps:=mods) (T:=7957138) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
