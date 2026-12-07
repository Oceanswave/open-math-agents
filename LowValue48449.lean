import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[50557699173297,63166909889552,54038701411122,59685907651727]
private def r48449 : RootData:=⟨48449,50557699173297⟩
private theorem cv48449 : Covers (48449^3) r48449.rs := r48449.cover (by unfold RootData.ok r48449; norm_num)
private theorem cover : Covers (48449^3) roots:=by
  rw [show roots=r48449.rs by decide +kernel]
  exact cv48449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48449 10664174 50557699173297=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48449 10664174 63166909889552=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48449 10664174 54038701411122=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48449 10664174 59685907651727=false := by decide +kernel
theorem low48449 : SquareGoal 48449:=by
  apply via_roots (ps:=mods) (T:=10664174) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
