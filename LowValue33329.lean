import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22560605958970,14461988511319,16771381561353,20251212908936]
private def r33329 : RootData:=⟨33329,22560605958970⟩
private theorem cv33329 : Covers (33329^3) r33329.rs := r33329.cover (by unfold RootData.ok r33329; norm_num)
private theorem cover : Covers (33329^3) roots:=by
  rw [show roots=r33329.rs by decide +kernel]
  exact cv33329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33329 6084619 22560605958970=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33329 6084619 14461988511319=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33329 6084619 16771381561353=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33329 6084619 20251212908936=false := by decide +kernel
theorem low33329 : SquareGoal 33329:=by
  apply via_roots (ps:=mods) (T:=6084619) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
