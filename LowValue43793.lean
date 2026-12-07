import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[79347792826037,4639598372220,67405725136014,16581666062243]
private def r43793 : RootData:=⟨43793,79347792826037⟩
private theorem cv43793 : Covers (43793^3) r43793.rs := r43793.cover (by unfold RootData.ok r43793; norm_num)
private theorem cover : Covers (43793^3) roots:=by
  rw [show roots=r43793.rs by decide +kernel]
  exact cv43793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43793 9164463 79347792826037=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43793 9164463 4639598372220=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43793 9164463 67405725136014=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43793 9164463 16581666062243=false := by decide +kernel
theorem low43793 : SquareGoal 43793:=by
  apply via_roots (ps:=mods) (T:=9164463) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
