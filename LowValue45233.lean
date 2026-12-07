import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[42218565360077,50329251304260,2434847907525,90112968756812]
private def r45233 : RootData:=⟨45233,42218565360077⟩
private theorem cv45233 : Covers (45233^3) r45233.rs := r45233.cover (by unfold RootData.ok r45233; norm_num)
private theorem cover : Covers (45233^3) roots:=by
  rw [show roots=r45233.rs by decide +kernel]
  exact cv45233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45233 9620177 42218565360077=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45233 9620177 50329251304260=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45233 9620177 2434847907525=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45233 9620177 90112968756812=false := by decide +kernel
theorem low45233 : SquareGoal 45233:=by
  apply via_roots (ps:=mods) (T:=9620177) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
