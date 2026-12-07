import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17261362266769,90052719334992,48056598945724,59257482656037]
private def r47521 : RootData:=⟨47521,17261362266769⟩
private theorem cv47521 : Covers (47521^3) r47521.rs := r47521.cover (by unfold RootData.ok r47521; norm_num)
private theorem cover : Covers (47521^3) roots:=by
  rw [show roots=r47521.rs by decide +kernel]
  exact cv47521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47521 10359251 17261362266769=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47521 10359251 90052719334992=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47521 10359251 48056598945724=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47521 10359251 59257482656037=false := by decide +kernel
theorem low47521 : SquareGoal 47521:=by
  apply via_roots (ps:=mods) (T:=10359251) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
