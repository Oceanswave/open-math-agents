import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[34706492001166,17981490360003,44600975756974,8087006604195]
private def r37489 : RootData:=⟨37489,34706492001166⟩
private theorem cv37489 : Covers (37489^3) r37489.rs := r37489.cover (by unfold RootData.ok r37489; norm_num)
private theorem cover : Covers (37489^3) roots:=by
  rw [show roots=r37489.rs by decide +kernel]
  exact cv37489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37489 7258648 34706492001166=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37489 7258648 17981490360003=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37489 7258648 44600975756974=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37489 7258648 8087006604195=false := by decide +kernel
theorem low37489 : SquareGoal 37489:=by
  apply via_roots (ps:=mods) (T:=7258648) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
