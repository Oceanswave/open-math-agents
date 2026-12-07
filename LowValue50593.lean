import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[4808459586753,124691996291104,92563566675298,36936889202559]
private def r50593 : RootData:=⟨50593,4808459586753⟩
private theorem cv50593 : Covers (50593^3) r50593.rs := r50593.cover (by unfold RootData.ok r50593; norm_num)
private theorem cover : Covers (50593^3) roots:=by
  rw [show roots=r50593.rs by decide +kernel]
  exact cv50593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50593 11379826 4808459586753=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50593 11379826 124691996291104=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50593 11379826 92563566675298=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50593 11379826 36936889202559=false := by decide +kernel
theorem low50593 : SquareGoal 50593:=by
  apply via_roots (ps:=mods) (T:=11379826) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
