import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[115529713961169,19958155197712,47750949078628,87736920080253]
private def r51361 : RootData:=⟨51361,115529713961169⟩
private theorem cv51361 : Covers (51361^3) r51361.rs := r51361.cover (by unfold RootData.ok r51361; norm_num)
private theorem cover : Covers (51361^3) roots:=by
  rw [show roots=r51361.rs by decide +kernel]
  exact cv51361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51361 11639925 115529713961169=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51361 11639925 19958155197712=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51361 11639925 47750949078628=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51361 11639925 87736920080253=false := by decide +kernel
theorem low51361 : SquareGoal 51361:=by
  apply via_roots (ps:=mods) (T:=11639925) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
