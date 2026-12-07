import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[346653072154,32032749263463,4066909918958,28312492416659]
private def r31873 : RootData:=⟨31873,346653072154⟩
private theorem cv31873 : Covers (31873^3) r31873.rs := r31873.cover (by unfold RootData.ok r31873; norm_num)
private theorem cover : Covers (31873^3) roots:=by
  rw [show roots=r31873.rs by decide +kernel]
  exact cv31873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31873 5690290 346653072154=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31873 5690290 32032749263463=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31873 5690290 4066909918958=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31873 5690290 28312492416659=false := by decide +kernel
theorem low31873 : SquareGoal 31873:=by
  apply via_roots (ps:=mods) (T:=5690290) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
