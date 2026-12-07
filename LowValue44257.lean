import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[69775663094243,16909728348350,25240223309151,61445168133442]
private def r44257 : RootData:=⟨44257,69775663094243⟩
private theorem cv44257 : Covers (44257^3) r44257.rs := r44257.cover (by unfold RootData.ok r44257; norm_num)
private theorem cover : Covers (44257^3) roots:=by
  rw [show roots=r44257.rs by decide +kernel]
  exact cv44257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44257 9310498 69775663094243=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44257 9310498 16909728348350=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44257 9310498 25240223309151=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44257 9310498 61445168133442=false := by decide +kernel
theorem low44257 : SquareGoal 44257:=by
  apply via_roots (ps:=mods) (T:=9310498) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
