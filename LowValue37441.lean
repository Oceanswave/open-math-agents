import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27627580992135,24858279164986,20033781235788,32452078921333]
private def r37441 : RootData:=⟨37441,27627580992135⟩
private theorem cv37441 : Covers (37441^3) r37441.rs := r37441.cover (by unfold RootData.ok r37441; norm_num)
private theorem cover : Covers (37441^3) roots:=by
  rw [show roots=r37441.rs by decide +kernel]
  exact cv37441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37441 7244712 27627580992135=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37441 7244712 24858279164986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37441 7244712 20033781235788=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37441 7244712 32452078921333=false := by decide +kernel
theorem low37441 : SquareGoal 37441:=by
  apply via_roots (ps:=mods) (T:=7244712) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
