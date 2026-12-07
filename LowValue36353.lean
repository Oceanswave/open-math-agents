import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[15994006934274,32047958824703,31966104787854,16075860971123]
private def r36353 : RootData:=⟨36353,15994006934274⟩
private theorem cv36353 : Covers (36353^3) r36353.rs := r36353.cover (by unfold RootData.ok r36353; norm_num)
private theorem cover : Covers (36353^3) roots:=by
  rw [show roots=r36353.rs by decide +kernel]
  exact cv36353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36353 6931231 15994006934274=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36353 6931231 32047958824703=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36353 6931231 31966104787854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36353 6931231 16075860971123=false := by decide +kernel
theorem low36353 : SquareGoal 36353:=by
  apply via_roots (ps:=mods) (T:=6931231) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
