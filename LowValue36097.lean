import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[13750684611542,33283468473131,16792708243888,30241444840785]
private def r36097 : RootData:=⟨36097,13750684611542⟩
private theorem cv36097 : Covers (36097^3) r36097.rs := r36097.cover (by unfold RootData.ok r36097; norm_num)
private theorem cover : Covers (36097^3) roots:=by
  rw [show roots=r36097.rs by decide +kernel]
  exact cv36097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36097 6858145 13750684611542=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36097 6858145 33283468473131=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36097 6858145 16792708243888=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36097 6858145 30241444840785=false := by decide +kernel
theorem low36097 : SquareGoal 36097:=by
  apply via_roots (ps:=mods) (T:=6858145) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
