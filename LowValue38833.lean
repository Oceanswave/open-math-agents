import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[18137271673560,40422965681977,50674244243748,7885993111789]
private def r38833 : RootData:=⟨38833,18137271673560⟩
private theorem cv38833 : Covers (38833^3) r38833.rs := r38833.cover (by unfold RootData.ok r38833; norm_num)
private theorem cover : Covers (38833^3) roots:=by
  rw [show roots=r38833.rs by decide +kernel]
  exact cv38833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38833 7652466 18137271673560=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38833 7652466 40422965681977=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38833 7652466 50674244243748=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38833 7652466 7885993111789=false := by decide +kernel
theorem low38833 : SquareGoal 38833:=by
  apply via_roots (ps:=mods) (T:=7652466) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
