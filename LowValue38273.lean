import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17263906418828,38799246233589,25592985373416,30470167279001]
private def r38273 : RootData:=⟨38273,17263906418828⟩
private theorem cv38273 : Covers (38273^3) r38273.rs := r38273.cover (by unfold RootData.ok r38273; norm_num)
private theorem cover : Covers (38273^3) roots:=by
  rw [show roots=r38273.rs by decide +kernel]
  exact cv38273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38273 7487533 17263906418828=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38273 7487533 38799246233589=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38273 7487533 25592985373416=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38273 7487533 30470167279001=false := by decide +kernel
theorem low38273 : SquareGoal 38273:=by
  apply via_roots (ps:=mods) (T:=7487533) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
