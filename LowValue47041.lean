import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11877716525719,92217227564202,42497541114606,61597402975315]
private def r47041 : RootData:=⟨47041,11877716525719⟩
private theorem cv47041 : Covers (47041^3) r47041.rs := r47041.cover (by unfold RootData.ok r47041; norm_num)
private theorem cover : Covers (47041^3) roots:=by
  rw [show roots=r47041.rs by decide +kernel]
  exact cv47041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47041 10202692 11877716525719=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47041 10202692 92217227564202=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47041 10202692 42497541114606=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47041 10202692 61597402975315=false := by decide +kernel
theorem low47041 : SquareGoal 47041:=by
  apply via_roots (ps:=mods) (T:=10202692) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
