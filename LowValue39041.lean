import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22033164077795,37473115668126,58107387081398,1398892664523]
private def r39041 : RootData:=⟨39041,22033164077795⟩
private theorem cv39041 : Covers (39041^3) r39041.rs := r39041.cover (by unfold RootData.ok r39041; norm_num)
private theorem cover : Covers (39041^3) roots:=by
  rw [show roots=r39041.rs by decide +kernel]
  exact cv39041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39041 7714031 22033164077795=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39041 7714031 37473115668126=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39041 7714031 58107387081398=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39041 7714031 1398892664523=false := by decide +kernel
theorem low39041 : SquareGoal 39041:=by
  apply via_roots (ps:=mods) (T:=7714031) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
