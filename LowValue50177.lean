import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[116507082480896,9825122414337,54192684987095,72139519908138]
private def r50177 : RootData:=⟨50177,116507082480896⟩
private theorem cv50177 : Covers (50177^3) r50177.rs := r50177.cover (by unfold RootData.ok r50177; norm_num)
private theorem cover : Covers (50177^3) roots:=by
  rw [show roots=r50177.rs by decide +kernel]
  exact cv50177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50177 11239760 116507082480896=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50177 11239760 9825122414337=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50177 11239760 54192684987095=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50177 11239760 72139519908138=false := by decide +kernel
theorem low50177 : SquareGoal 50177:=by
  apply via_roots (ps:=mods) (T:=11239760) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
