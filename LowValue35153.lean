import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[25973227036019,17466509490558,13855621201157,29584115325420]
private def r35153 : RootData:=⟨35153,25973227036019⟩
private theorem cv35153 : Covers (35153^3) r35153.rs := r35153.cover (by unfold RootData.ok r35153; norm_num)
private theorem cover : Covers (35153^3) roots:=by
  rw [show roots=r35153.rs by decide +kernel]
  exact cv35153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35153 6590882 25973227036019=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35153 6590882 17466509490558=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35153 6590882 13855621201157=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35153 6590882 29584115325420=false := by decide +kernel
theorem low35153 : SquareGoal 35153:=by
  apply via_roots (ps:=mods) (T:=6590882) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
