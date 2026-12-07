import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[46185617829301,108504222990940,97806713649735,56883127170506]
private def r53681 : RootData:=⟨53681,46185617829301⟩
private theorem cv53681 : Covers (53681^3) r53681.rs := r53681.cover (by unfold RootData.ok r53681; norm_num)
private theorem cover : Covers (53681^3) roots:=by
  rw [show roots=r53681.rs by decide +kernel]
  exact cv53681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53681 12437437 46185617829301=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53681 12437437 108504222990940=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53681 12437437 97806713649735=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53681 12437437 56883127170506=false := by decide +kernel
theorem low53681 : SquareGoal 53681:=by
  apply via_roots (ps:=mods) (T:=12437437) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
