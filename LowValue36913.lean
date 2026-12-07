import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[35377127234045,14919403266452,30679290308088,19617240192409]
private def r36913 : RootData:=⟨36913,35377127234045⟩
private theorem cv36913 : Covers (36913^3) r36913.rs := r36913.cover (by unfold RootData.ok r36913; norm_num)
private theorem cover : Covers (36913^3) roots:=by
  rw [show roots=r36913.rs by decide +kernel]
  exact cv36913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36913 7092004 35377127234045=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36913 7092004 14919403266452=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36913 7092004 30679290308088=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36913 7092004 19617240192409=false := by decide +kernel
theorem low36913 : SquareGoal 36913:=by
  apply via_roots (ps:=mods) (T:=7092004) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
