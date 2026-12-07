import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[43260535591739,14220636922118,29343411402877,28137761110980]
private def r38593 : RootData:=⟨38593,43260535591739⟩
private theorem cv38593 : Covers (38593^3) r38593.rs := r38593.cover (by unfold RootData.ok r38593; norm_num)
private theorem cover : Covers (38593^3) roots:=by
  rw [show roots=r38593.rs by decide +kernel]
  exact cv38593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38593 7581633 43260535591739=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38593 7581633 14220636922118=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38593 7581633 29343411402877=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38593 7581633 28137761110980=false := by decide +kernel
theorem low38593 : SquareGoal 38593:=by
  apply via_roots (ps:=mods) (T:=7581633) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
