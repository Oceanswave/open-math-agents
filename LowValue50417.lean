import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[65839181627925,62314474233788,34994455269391,93159200592322]
private def r50417 : RootData:=⟨50417,65839181627925⟩
private theorem cv50417 : Covers (50417^3) r50417.rs := r50417.cover (by unfold RootData.ok r50417; norm_num)
private theorem cover : Covers (50417^3) roots:=by
  rw [show roots=r50417.rs by decide +kernel]
  exact cv50417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50417 11320497 65839181627925=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50417 11320497 62314474233788=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50417 11320497 34994455269391=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50417 11320497 93159200592322=false := by decide +kernel
theorem low50417 : SquareGoal 50417:=by
  apply via_roots (ps:=mods) (T:=11320497) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
