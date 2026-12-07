import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[30925353052154,14684910673335,2168105855576,43442157869913]
private def r35729 : RootData:=⟨35729,30925353052154⟩
private theorem cv35729 : Covers (35729^3) r35729.rs := r35729.cover (by unfold RootData.ok r35729; norm_num)
private theorem cover : Covers (35729^3) roots:=by
  rw [show roots=r35729.rs by decide +kernel]
  exact cv35729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35729 6753537 30925353052154=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35729 6753537 14684910673335=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35729 6753537 2168105855576=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35729 6753537 43442157869913=false := by decide +kernel
theorem low35729 : SquareGoal 35729:=by
  apply via_roots (ps:=mods) (T:=6753537) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
