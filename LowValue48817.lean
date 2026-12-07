import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[70734798477033,45600969277480,48740142949018,67595624805495]
private def r48817 : RootData:=⟨48817,70734798477033⟩
private theorem cv48817 : Covers (48817^3) r48817.rs := r48817.cover (by unfold RootData.ok r48817; norm_num)
private theorem cover : Covers (48817^3) roots:=by
  rw [show roots=r48817.rs by decide +kernel]
  exact cv48817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48817 10785905 70734798477033=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48817 10785905 45600969277480=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48817 10785905 48740142949018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48817 10785905 67595624805495=false := by decide +kernel
theorem low48817 : SquareGoal 48817:=by
  apply via_roots (ps:=mods) (T:=10785905) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
