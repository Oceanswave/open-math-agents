import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[32822331126906,60612184870727,69279140889561,24155375108072]
private def r45377 : RootData:=⟨45377,32822331126906⟩
private theorem cv45377 : Covers (45377^3) r45377.rs := r45377.cover (by unfold RootData.ok r45377; norm_num)
private theorem cover : Covers (45377^3) roots:=by
  rw [show roots=r45377.rs by decide +kernel]
  exact cv45377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45377 9666153 32822331126906=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45377 9666153 60612184870727=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45377 9666153 69279140889561=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45377 9666153 24155375108072=false := by decide +kernel
theorem low45377 : SquareGoal 45377:=by
  apply via_roots (ps:=mods) (T:=9666153) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
