import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[2837809385792,90004947537249,5239259418821,87603497504220]
private def r45281 : RootData:=⟨45281,2837809385792⟩
private theorem cv45281 : Covers (45281^3) r45281.rs := r45281.cover (by unfold RootData.ok r45281; norm_num)
private theorem cover : Covers (45281^3) roots:=by
  rw [show roots=r45281.rs by decide +kernel]
  exact cv45281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45281 9635494 2837809385792=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45281 9635494 90004947537249=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45281 9635494 5239259418821=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45281 9635494 87603497504220=false := by decide +kernel
theorem low45281 : SquareGoal 45281:=by
  apply via_roots (ps:=mods) (T:=9635494) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
