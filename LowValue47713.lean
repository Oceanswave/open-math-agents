import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[31455503584440,77164589911657,89840906454218,18779187041879]
private def r47713 : RootData:=⟨47713,31455503584440⟩
private theorem cv47713 : Covers (47713^3) r47713.rs := r47713.cover (by unfold RootData.ok r47713; norm_num)
private theorem cover : Covers (47713^3) roots:=by
  rw [show roots=r47713.rs by decide +kernel]
  exact cv47713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47713 10422096 31455503584440=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47713 10422096 77164589911657=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47713 10422096 89840906454218=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47713 10422096 18779187041879=false := by decide +kernel
theorem low47713 : SquareGoal 47713:=by
  apply via_roots (ps:=mods) (T:=10422096) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
