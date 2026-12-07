import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[54248986528373,71721011768316,71051353357278,54918644939411]
private def r50129 : RootData:=⟨50129,54248986528373⟩
private theorem cv50129 : Covers (50129^3) r50129.rs := r50129.cover (by unfold RootData.ok r50129; norm_num)
private theorem cover : Covers (50129^3) roots:=by
  rw [show roots=r50129.rs by decide +kernel]
  exact cv50129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50129 11223635 54248986528373=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50129 11223635 71721011768316=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50129 11223635 71051353357278=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50129 11223635 54918644939411=false := by decide +kernel
theorem low50129 : SquareGoal 50129:=by
  apply via_roots (ps:=mods) (T:=11223635) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
