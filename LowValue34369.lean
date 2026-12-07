import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20842966914740,19754663750669,24867821708413,15729808956996]
private def r34369 : RootData:=⟨34369,20842966914740⟩
private theorem cv34369 : Covers (34369^3) r34369.rs := r34369.cover (by unfold RootData.ok r34369; norm_num)
private theorem cover : Covers (34369^3) roots:=by
  rw [show roots=r34369.rs by decide +kernel]
  exact cv34369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34369 6371627 20842966914740=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34369 6371627 19754663750669=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34369 6371627 24867821708413=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34369 6371627 15729808956996=false := by decide +kernel
theorem low34369 : SquareGoal 34369:=by
  apply via_roots (ps:=mods) (T:=6371627) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
