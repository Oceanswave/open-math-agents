import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[110142434537070,16916265159347,26175178364574,100883521331843]
private def r50273 : RootData:=⟨50273,110142434537070⟩
private theorem cv50273 : Covers (50273^3) r50273.rs := r50273.cover (by unfold RootData.ok r50273; norm_num)
private theorem cover : Covers (50273^3) roots:=by
  rw [show roots=r50273.rs by decide +kernel]
  exact cv50273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50273 11272031 110142434537070=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50273 11272031 16916265159347=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50273 11272031 26175178364574=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50273 11272031 100883521331843=false := by decide +kernel
theorem low50273 : SquareGoal 50273:=by
  apply via_roots (ps:=mods) (T:=11272031) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
