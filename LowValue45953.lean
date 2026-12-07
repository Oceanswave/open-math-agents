import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[53843192672756,43194756065421,89040582072113,7997366666064]
private def r45953 : RootData:=⟨45953,53843192672756⟩
private theorem cv45953 : Covers (45953^3) r45953.rs := r45953.cover (by unfold RootData.ok r45953; norm_num)
private theorem cover : Covers (45953^3) roots:=by
  rw [show roots=r45953.rs by decide +kernel]
  exact cv45953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45953 9850784 53843192672756=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45953 9850784 43194756065421=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45953 9850784 89040582072113=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45953 9850784 7997366666064=false := by decide +kernel
theorem low45953 : SquareGoal 45953:=by
  apply via_roots (ps:=mods) (T:=9850784) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
