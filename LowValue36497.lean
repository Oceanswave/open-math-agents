import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36353713711090,12261422024383,10073591376568,38541544358905]
private def r36497 : RootData:=⟨36497,36353713711090⟩
private theorem cv36497 : Covers (36497^3) r36497.rs := r36497.cover (by unfold RootData.ok r36497; norm_num)
private theorem cover : Covers (36497^3) roots:=by
  rw [show roots=r36497.rs by decide +kernel]
  exact cv36497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36497 6972455 36353713711090=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36497 6972455 12261422024383=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36497 6972455 10073591376568=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36497 6972455 38541544358905=false := by decide +kernel
theorem low36497 : SquareGoal 36497:=by
  apply via_roots (ps:=mods) (T:=6972455) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
