import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[2434603726945,104338410860176,6132531123965,100640483463156]
private def r47441 : RootData:=⟨47441,2434603726945⟩
private theorem cv47441 : Covers (47441^3) r47441.rs := r47441.cover (by unfold RootData.ok r47441; norm_num)
private theorem cover : Covers (47441^3) roots:=by
  rw [show roots=r47441.rs by decide +kernel]
  exact cv47441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47441 10333102 2434603726945=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47441 10333102 104338410860176=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47441 10333102 6132531123965=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47441 10333102 100640483463156=false := by decide +kernel
theorem low47441 : SquareGoal 47441:=by
  apply via_roots (ps:=mods) (T:=10333102) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
