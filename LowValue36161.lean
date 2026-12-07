import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[6665130480567,40619641160714,8815680221627,38469091419654]
private def r36161 : RootData:=⟨36161,6665130480567⟩
private theorem cv36161 : Covers (36161^3) r36161.rs := r36161.cover (by unfold RootData.ok r36161; norm_num)
private theorem cover : Covers (36161^3) roots:=by
  rw [show roots=r36161.rs by decide +kernel]
  exact cv36161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36161 6876392 6665130480567=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36161 6876392 40619641160714=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36161 6876392 8815680221627=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36161 6876392 38469091419654=false := by decide +kernel
theorem low36161 : SquareGoal 36161:=by
  apply via_roots (ps:=mods) (T:=6876392) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
