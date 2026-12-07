import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[21365829927465,23452487798296,36748694847054,8069622878707]
private def r35521 : RootData:=⟨35521,21365829927465⟩
private theorem cv35521 : Covers (35521^3) r35521.rs := r35521.cover (by unfold RootData.ok r35521; norm_num)
private theorem cover : Covers (35521^3) roots:=by
  rw [show roots=r35521.rs by decide +kernel]
  exact cv35521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35521 6694648 21365829927465=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35521 6694648 23452487798296=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35521 6694648 36748694847054=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35521 6694648 8069622878707=false := by decide +kernel
theorem low35521 : SquareGoal 35521:=by
  apply via_roots (ps:=mods) (T:=6694648) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
