import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[45971814553048,2388019441689,22843723912401,25516110082336]
private def r36433 : RootData:=⟨36433,45971814553048⟩
private theorem cv36433 : Covers (36433^3) r36433.rs := r36433.cover (by unfold RootData.ok r36433; norm_num)
private theorem cover : Covers (36433^3) roots:=by
  rw [show roots=r36433.rs by decide +kernel]
  exact cv36433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36433 6954123 45971814553048=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36433 6954123 2388019441689=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36433 6954123 22843723912401=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36433 6954123 25516110082336=false := by decide +kernel
theorem low36433 : SquareGoal 36433:=by
  apply via_roots (ps:=mods) (T:=6954123) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
