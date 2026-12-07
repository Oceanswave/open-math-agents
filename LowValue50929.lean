import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[52767481029045,79330276886044,39129187685225,92968570229864]
private def r50929 : RootData:=⟨50929,52767481029045⟩
private theorem cv50929 : Covers (50929^3) r50929.rs := r50929.cover (by unfold RootData.ok r50929; norm_num)
private theorem cover : Covers (50929^3) roots:=by
  rw [show roots=r50929.rs by decide +kernel]
  exact cv50929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50929 11493378 52767481029045=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50929 11493378 79330276886044=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50929 11493378 39129187685225=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50929 11493378 92968570229864=false := by decide +kernel
theorem low50929 : SquareGoal 50929:=by
  apply via_roots (ps:=mods) (T:=11493378) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
