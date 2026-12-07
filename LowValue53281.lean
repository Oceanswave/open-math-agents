import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[55004727809680,96252836177361,17339515604639,133918048382402]
private def r53281 : RootData:=⟨53281,55004727809680⟩
private theorem cv53281 : Covers (53281^3) r53281.rs := r53281.cover (by unfold RootData.ok r53281; norm_num)
private theorem cover : Covers (53281^3) roots:=by
  rw [show roots=r53281.rs by decide +kernel]
  exact cv53281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53281 12298681 55004727809680=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53281 12298681 96252836177361=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53281 12298681 17339515604639=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53281 12298681 133918048382402=false := by decide +kernel
theorem low53281 : SquareGoal 53281:=by
  apply via_roots (ps:=mods) (T:=12298681) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
