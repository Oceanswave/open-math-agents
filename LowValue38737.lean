import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27652069276502,30474936305051,38655298199106,19471707382447]
private def r38737 : RootData:=⟨38737,27652069276502⟩
private theorem cv38737 : Covers (38737^3) r38737.rs := r38737.cover (by unfold RootData.ok r38737; norm_num)
private theorem cover : Covers (38737^3) roots:=by
  rw [show roots=r38737.rs by decide +kernel]
  exact cv38737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38737 7624106 27652069276502=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38737 7624106 30474936305051=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38737 7624106 38655298199106=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38737 7624106 19471707382447=false := by decide +kernel
theorem low38737 : SquareGoal 38737:=by
  apply via_roots (ps:=mods) (T:=7624106) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
