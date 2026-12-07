import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[73836551314262,35221222572171,68510126880570,40547647005863]
private def r47777 : RootData:=⟨47777,73836551314262⟩
private theorem cv47777 : Covers (47777^3) r47777.rs := r47777.cover (by unfold RootData.ok r47777; norm_num)
private theorem cover : Covers (47777^3) roots:=by
  rw [show roots=r47777.rs by decide +kernel]
  exact cv47777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47777 10443073 73836551314262=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47777 10443073 35221222572171=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47777 10443073 68510126880570=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47777 10443073 40547647005863=false := by decide +kernel
theorem low47777 : SquareGoal 47777:=by
  apply via_roots (ps:=mods) (T:=10443073) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
