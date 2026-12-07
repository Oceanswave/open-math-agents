import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[31681189514004,15792129163325,31165684346896,16307634330433]
private def r36209 : RootData:=⟨36209,31681189514004⟩
private theorem cv36209 : Covers (36209^3) r36209.rs := r36209.cover (by unfold RootData.ok r36209; norm_num)
private theorem cover : Covers (36209^3) roots:=by
  rw [show roots=r36209.rs by decide +kernel]
  exact cv36209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36209 6890088 31681189514004=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36209 6890088 15792129163325=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36209 6890088 31165684346896=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36209 6890088 16307634330433=false := by decide +kernel
theorem low36209 : SquareGoal 36209:=by
  apply via_roots (ps:=mods) (T:=6890088) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
