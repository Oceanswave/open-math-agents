import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[71935761571692,42127194487781,87279250449588,26783705609885]
private def r48497 : RootData:=⟨48497,71935761571692⟩
private theorem cv48497 : Covers (48497^3) r48497.rs := r48497.cover (by unfold RootData.ok r48497; norm_num)
private theorem cover : Covers (48497^3) roots:=by
  rw [show roots=r48497.rs by decide +kernel]
  exact cv48497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48497 10680026 71935761571692=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48497 10680026 42127194487781=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48497 10680026 87279250449588=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48497 10680026 26783705609885=false := by decide +kernel
theorem low48497 : SquareGoal 48497:=by
  apply via_roots (ps:=mods) (T:=10680026) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
