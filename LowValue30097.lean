import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10664032433008,16598715289665,18537703938432,8725043784241]
private def r30097 : RootData:=⟨30097,10664032433008⟩
private theorem cv30097 : Covers (30097^3) r30097.rs := r30097.cover (by unfold RootData.ok r30097; norm_num)
private theorem cover : Covers (30097^3) roots:=by
  rw [show roots=r30097.rs by decide +kernel]
  exact cv30097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30097 5221374 10664032433008=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30097 5221374 16598715289665=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30097 5221374 18537703938432=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30097 5221374 8725043784241=false := by decide +kernel
theorem low30097 : SquareGoal 30097:=by
  apply via_roots (ps:=mods) (T:=5221374) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
