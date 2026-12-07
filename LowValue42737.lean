import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[72828592434992,5228451174561,47026743832932,31030299776621]
private def r42737 : RootData:=⟨42737,72828592434992⟩
private theorem cv42737 : Covers (42737^3) r42737.rs := r42737.cover (by unfold RootData.ok r42737; norm_num)
private theorem cover : Covers (42737^3) roots:=by
  rw [show roots=r42737.rs by decide +kernel]
  exact cv42737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42737 8834989 72828592434992=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42737 8834989 5228451174561=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42737 8834989 47026743832932=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42737 8834989 31030299776621=false := by decide +kernel
theorem low42737 : SquareGoal 42737:=by
  apply via_roots (ps:=mods) (T:=8834989) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
