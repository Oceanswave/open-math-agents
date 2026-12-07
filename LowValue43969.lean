import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[34869913804780,50134165017429,73636271031479,11367807790730]
private def r43969 : RootData:=⟨43969,34869913804780⟩
private theorem cv43969 : Covers (43969^3) r43969.rs := r43969.cover (by unfold RootData.ok r43969; norm_num)
private theorem cover : Covers (43969^3) roots:=by
  rw [show roots=r43969.rs by decide +kernel]
  exact cv43969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43969 9219765 34869913804780=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43969 9219765 50134165017429=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43969 9219765 73636271031479=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43969 9219765 11367807790730=false := by decide +kernel
theorem low43969 : SquareGoal 43969:=by
  apply via_roots (ps:=mods) (T:=9219765) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
