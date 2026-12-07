import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[92373707607819,39102524502230,102349227294433,29127004815616]
private def r50849 : RootData:=⟨50849,92373707607819⟩
private theorem cv50849 : Covers (50849^3) r50849.rs := r50849.cover (by unfold RootData.ok r50849; norm_num)
private theorem cover : Covers (50849^3) roots:=by
  rw [show roots=r50849.rs by decide +kernel]
  exact cv50849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50849 11466308 92373707607819=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50849 11466308 39102524502230=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50849 11466308 102349227294433=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50849 11466308 29127004815616=false := by decide +kernel
theorem low50849 : SquareGoal 50849:=by
  apply via_roots (ps:=mods) (T:=11466308) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
