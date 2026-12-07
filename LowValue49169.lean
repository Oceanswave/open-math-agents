import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[78804481994320,40066028299489,8687234909960,110183275383849]
private def r49169 : RootData:=⟨49169,78804481994320⟩
private theorem cv49169 : Covers (49169^3) r49169.rs := r49169.cover (by unfold RootData.ok r49169; norm_num)
private theorem cover : Covers (49169^3) roots:=by
  rw [show roots=r49169.rs by decide +kernel]
  exact cv49169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49169 10902775 78804481994320=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49169 10902775 40066028299489=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49169 10902775 8687234909960=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49169 10902775 110183275383849=false := by decide +kernel
theorem low49169 : SquareGoal 49169:=by
  apply via_roots (ps:=mods) (T:=10902775) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
