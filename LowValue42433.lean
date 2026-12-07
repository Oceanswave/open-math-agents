import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[43580508576483,32822632220254,44195527619245,32207613177492]
private def r42433 : RootData:=⟨42433,43580508576483⟩
private theorem cv42433 : Covers (42433^3) r42433.rs := r42433.cover (by unfold RootData.ok r42433; norm_num)
private theorem cover : Covers (42433^3) roots:=by
  rw [show roots=r42433.rs by decide +kernel]
  exact cv42433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42433 8740889 43580508576483=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42433 8740889 32822632220254=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42433 8740889 44195527619245=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42433 8740889 32207613177492=false := by decide +kernel
theorem low42433 : SquareGoal 42433:=by
  apply via_roots (ps:=mods) (T:=8740889) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
