import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[21812790275049,15853330804712,12898001978702,24768119101059]
private def r33521 : RootData:=⟨33521,21812790275049⟩
private theorem cv33521 : Covers (33521^3) r33521.rs := r33521.cover (by unfold RootData.ok r33521; norm_num)
private theorem cover : Covers (33521^3) roots:=by
  rw [show roots=r33521.rs by decide +kernel]
  exact cv33521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33521 6137273 21812790275049=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33521 6137273 15853330804712=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33521 6137273 12898001978702=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33521 6137273 24768119101059=false := by decide +kernel
theorem low33521 : SquareGoal 33521:=by
  apply via_roots (ps:=mods) (T:=6137273) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
