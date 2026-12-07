import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[87991626903587,22939406958062,60527248110006,50403785751643]
private def r48049 : RootData:=⟨48049,87991626903587⟩
private theorem cv48049 : Covers (48049^3) r48049.rs := r48049.cover (by unfold RootData.ok r48049; norm_num)
private theorem cover : Covers (48049^3) roots:=by
  rw [show roots=r48049.rs by decide +kernel]
  exact cv48049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48049 10532380 87991626903587=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48049 10532380 22939406958062=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48049 10532380 60527248110006=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48049 10532380 50403785751643=false := by decide +kernel
theorem low48049 : SquareGoal 48049:=by
  apply via_roots (ps:=mods) (T:=10532380) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
