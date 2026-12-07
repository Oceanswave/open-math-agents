import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[95473715933121,49469335298768,133605294922186,11337756309703]
private def r52529 : RootData:=⟨52529,95473715933121⟩
private theorem cv52529 : Covers (52529^3) r52529.rs := r52529.cover (by unfold RootData.ok r52529; norm_num)
private theorem cover : Covers (52529^3) roots:=by
  rw [show roots=r52529.rs by decide +kernel]
  exact cv52529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52529 12039229 95473715933121=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52529 12039229 49469335298768=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52529 12039229 133605294922186=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52529 12039229 11337756309703=false := by decide +kernel
theorem low52529 : SquareGoal 52529:=by
  apply via_roots (ps:=mods) (T:=12039229) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
