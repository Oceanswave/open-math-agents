import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[23245484788788,5387472149069,10483526616268,18149430321589]
private def r30593 : RootData:=⟨30593,23245484788788⟩
private theorem cv30593 : Covers (30593^3) r30593.rs := r30593.cover (by unfold RootData.ok r30593; norm_num)
private theorem cover : Covers (30593^3) roots:=by
  rw [show roots=r30593.rs by decide +kernel]
  exact cv30593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30593 5350977 23245484788788=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30593 5350977 5387472149069=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30593 5350977 10483526616268=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30593 5350977 18149430321589=false := by decide +kernel
theorem low30593 : SquareGoal 30593:=by
  apply via_roots (ps:=mods) (T:=5350977) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
