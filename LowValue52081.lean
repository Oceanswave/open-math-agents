import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[80933206122226,60332889925215,81037535234746,60228560812695]
private def r52081 : RootData:=⟨52081,80933206122226⟩
private theorem cv52081 : Covers (52081^3) r52081.rs := r52081.cover (by unfold RootData.ok r52081; norm_num)
private theorem cover : Covers (52081^3) roots:=by
  rw [show roots=r52081.rs by decide +kernel]
  exact cv52081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52081 11885541 80933206122226=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52081 11885541 60332889925215=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52081 11885541 81037535234746=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52081 11885541 60228560812695=false := by decide +kernel
theorem low52081 : SquareGoal 52081:=by
  apply via_roots (ps:=mods) (T:=11885541) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
