import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[99663047320998,58229993758651,15307732044820,142585309034829]
private def r54049 : RootData:=⟨54049,99663047320998⟩
private theorem cv54049 : Covers (54049^3) r54049.rs := r54049.cover (by unfold RootData.ok r54049; norm_num)
private theorem cover : Covers (54049^3) roots:=by
  rw [show roots=r54049.rs by decide +kernel]
  exact cv54049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54049 12565549 99663047320998=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54049 12565549 58229993758651=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54049 12565549 15307732044820=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54049 12565549 142585309034829=false := by decide +kernel
theorem low54049 : SquareGoal 54049:=by
  apply via_roots (ps:=mods) (T:=12565549) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
