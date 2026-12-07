import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[71052323405776,86420424756225,96569156492491,60903591669510]
private def r54001 : RootData:=⟨54001,71052323405776⟩
private theorem cv54001 : Covers (54001^3) r54001.rs := r54001.cover (by unfold RootData.ok r54001; norm_num)
private theorem cover : Covers (54001^3) roots:=by
  rw [show roots=r54001.rs by decide +kernel]
  exact cv54001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54001 12548814 71052323405776=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54001 12548814 86420424756225=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54001 12548814 96569156492491=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54001 12548814 60903591669510=false := by decide +kernel
theorem low54001 : SquareGoal 54001:=by
  apply via_roots (ps:=mods) (T:=12548814) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
