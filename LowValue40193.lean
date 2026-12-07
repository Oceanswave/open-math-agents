import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[33051758798697,31879118270360,35885901631902,29044975437155]
private def r40193 : RootData:=⟨40193,33051758798697⟩
private theorem cv40193 : Covers (40193^3) r40193.rs := r40193.cover (by unfold RootData.ok r40193; norm_num)
private theorem cover : Covers (40193^3) roots:=by
  rw [show roots=r40193.rs by decide +kernel]
  exact cv40193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40193 8057969 33051758798697=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40193 8057969 31879118270360=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40193 8057969 35885901631902=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40193 8057969 29044975437155=false := by decide +kernel
theorem low40193 : SquareGoal 40193:=by
  apply via_roots (ps:=mods) (T:=8057969) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
