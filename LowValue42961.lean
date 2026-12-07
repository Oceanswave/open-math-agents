import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[73395810050813,5895053098868,57370612303830,21920250845851]
private def r42961 : RootData:=⟨42961,73395810050813⟩
private theorem cv42961 : Covers (42961^3) r42961.rs := r42961.cover (by unfold RootData.ok r42961; norm_num)
private theorem cover : Covers (42961^3) roots:=by
  rw [show roots=r42961.rs by decide +kernel]
  exact cv42961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42961 8904541 73395810050813=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42961 8904541 5895053098868=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42961 8904541 57370612303830=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42961 8904541 21920250845851=false := by decide +kernel
theorem low42961 : SquareGoal 42961:=by
  apply via_roots (ps:=mods) (T:=8904541) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
