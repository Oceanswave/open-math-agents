import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36388121551609,26471519316472,52270210263156,10589430604925]
private def r39761 : RootData:=⟨39761,36388121551609⟩
private theorem cv39761 : Covers (39761^3) r39761.rs := r39761.cover (by unfold RootData.ok r39761; norm_num)
private theorem cover : Covers (39761^3) roots:=by
  rw [show roots=r39761.rs by decide +kernel]
  exact cv39761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39761 7928407 36388121551609=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39761 7928407 26471519316472=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39761 7928407 52270210263156=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39761 7928407 10589430604925=false := by decide +kernel
theorem low39761 : SquareGoal 39761:=by
  apply via_roots (ps:=mods) (T:=7928407) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
