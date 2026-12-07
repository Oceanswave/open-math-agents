import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36745666738912,35666974685329,29517969701234,42894671723007]
private def r41681 : RootData:=⟨41681,36745666738912⟩
private theorem cv41681 : Covers (41681^3) r41681.rs := r41681.cover (by unfold RootData.ok r41681; norm_num)
private theorem cover : Covers (41681^3) roots:=by
  rw [show roots=r41681.rs by decide +kernel]
  exact cv41681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41681 8509561 36745666738912=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41681 8509561 35666974685329=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41681 8509561 29517969701234=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41681 8509561 42894671723007=false := by decide +kernel
theorem low41681 : SquareGoal 41681:=by
  apply via_roots (ps:=mods) (T:=8509561) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
