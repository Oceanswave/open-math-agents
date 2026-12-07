import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[47697382245106,41359735016287,42007625251528,47049492009865]
private def r44657 : RootData:=⟨44657,47697382245106⟩
private theorem cv44657 : Covers (44657^3) r44657.rs := r44657.cover (by unfold RootData.ok r44657; norm_num)
private theorem cover : Covers (44657^3) roots:=by
  rw [show roots=r44657.rs by decide +kernel]
  exact cv44657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44657 9437007 47697382245106=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44657 9437007 41359735016287=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44657 9437007 42007625251528=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44657 9437007 47049492009865=false := by decide +kernel
theorem low44657 : SquareGoal 44657:=by
  apply via_roots (ps:=mods) (T:=9437007) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
