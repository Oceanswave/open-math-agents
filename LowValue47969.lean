import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[102505582576510,7872283777699,47433015283239,62944851070970]
private def r47969 : RootData:=⟨47969,102505582576510⟩
private theorem cv47969 : Covers (47969^3) r47969.rs := r47969.cover (by unfold RootData.ok r47969; norm_num)
private theorem cover : Covers (47969^3) roots:=by
  rw [show roots=r47969.rs by decide +kernel]
  exact cv47969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47969 10506087 102505582576510=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47969 10506087 7872283777699=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47969 10506087 47433015283239=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47969 10506087 62944851070970=false := by decide +kernel
theorem low47969 : SquareGoal 47969:=by
  apply via_roots (ps:=mods) (T:=10506087) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
