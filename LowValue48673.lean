import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[49552332825164,65756969772053,65479782050060,49829520547157]
private def r48673 : RootData:=⟨48673,49552332825164⟩
private theorem cv48673 : Covers (48673^3) r48673.rs := r48673.cover (by unfold RootData.ok r48673; norm_num)
private theorem cover : Covers (48673^3) roots:=by
  rw [show roots=r48673.rs by decide +kernel]
  exact cv48673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48673 10738216 49552332825164=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48673 10738216 65756969772053=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48673 10738216 65479782050060=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48673 10738216 49829520547157=false := by decide +kernel
theorem low48673 : SquareGoal 48673:=by
  apply via_roots (ps:=mods) (T:=10738216) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
