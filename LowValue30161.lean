import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[18869703175941,8567333887340,24247111256761,3189925806520]
private def r30161 : RootData:=⟨30161,18869703175941⟩
private theorem cv30161 : Covers (30161^3) r30161.rs := r30161.cover (by unfold RootData.ok r30161; norm_num)
private theorem cover : Covers (30161^3) roots:=by
  rw [show roots=r30161.rs by decide +kernel]
  exact cv30161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30161 5238037 18869703175941=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30161 5238037 8567333887340=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30161 5238037 24247111256761=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30161 5238037 3189925806520=false := by decide +kernel
theorem low30161 : SquareGoal 30161:=by
  apply via_roots (ps:=mods) (T:=5238037) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
