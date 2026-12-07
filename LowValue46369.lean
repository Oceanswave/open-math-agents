import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[39679420829670,16256025664855,31576028469719,24359418024806,83441226796554,60017831631739,75337834436603,68121223991690,90178370429833,66754975265018,82074978069882,74858367624969,32942277196391,9518882031576,24838884836440,17622274391527]
private def r89 : RootData:=⟨89,270241⟩
private theorem cv89 : Covers (89^3) r89.rs := r89.cover (by unfold RootData.ok r89; norm_num)
private def r521 : RootData:=⟨521,7970573⟩
private theorem cv521 : Covers (521^3) r521.rs := r521.cover (by unfold RootData.ok r521; norm_num)
private theorem cover : Covers (46369^3) roots:=by
  rw [show roots=compose (89^3) (521^3) r89.rs r521.rs by decide +kernel,show 46369^3=89^3*521^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv89 cv521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46369 9984851 39679420829670=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46369 9984851 16256025664855=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46369 9984851 31576028469719=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46369 9984851 24359418024806=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 46369 9984851 83441226796554=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 46369 9984851 60017831631739=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 46369 9984851 75337834436603=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 46369 9984851 68121223991690=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 46369 9984851 90178370429833=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 46369 9984851 66754975265018=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 46369 9984851 82074978069882=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 46369 9984851 74858367624969=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 46369 9984851 32942277196391=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 46369 9984851 9518882031576=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 46369 9984851 24838884836440=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 46369 9984851 17622274391527=false := by decide +kernel
theorem low46369 : SquareGoal 46369:=by
  apply via_roots (ps:=mods) (T:=9984851) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
end PowerfulEuclid.Cube.Primitive.Masks
