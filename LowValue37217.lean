import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[40629581425857,10919874671456,39970449924186,11579006173127]
private def r37217 : RootData:=⟨37217,40629581425857⟩
private theorem cv37217 : Covers (37217^3) r37217.rs := r37217.cover (by unfold RootData.ok r37217; norm_num)
private theorem cover : Covers (37217^3) roots:=by
  rw [show roots=r37217.rs by decide +kernel]
  exact cv37217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37217 7179794 40629581425857=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37217 7179794 10919874671456=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37217 7179794 39970449924186=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37217 7179794 11579006173127=false := by decide +kernel
theorem low37217 : SquareGoal 37217:=by
  apply via_roots (ps:=mods) (T:=7179794) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
