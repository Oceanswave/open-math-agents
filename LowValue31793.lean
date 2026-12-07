import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27757622962845,4378577671412,27504789334101,4631411300156]
private def r31793 : RootData:=⟨31793,27757622962845⟩
private theorem cv31793 : Covers (31793^3) r31793.rs := r31793.cover (by unfold RootData.ok r31793; norm_num)
private theorem cover : Covers (31793^3) roots:=by
  rw [show roots=r31793.rs by decide +kernel]
  exact cv31793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31793 5668880 27757622962845=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31793 5668880 4378577671412=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31793 5668880 27504789334101=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31793 5668880 4631411300156=false := by decide +kernel
theorem low31793 : SquareGoal 31793:=by
  apply via_roots (ps:=mods) (T:=5668880) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
