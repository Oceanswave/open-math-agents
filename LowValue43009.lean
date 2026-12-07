import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[55380191088079,43728625514412,62273683636884,36835132965607,35828307935317,24176742361650,42721800484122,17283249812845,7555532279360,75460900155422,14449024828165,68567407606617,4096033294307,72001401170369,10989525843112,65107908621564]
private def r41 : RootData:=⟨41,22629⟩
private theorem cv41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r1049 : RootData:=⟨1049,503631655⟩
private theorem cv1049 : Covers (1049^3) r1049.rs := r1049.cover (by unfold RootData.ok r1049; norm_num)
private theorem cover : Covers (43009^3) roots:=by
  rw [show roots=compose (41^3) (1049^3) r41.rs r1049.rs by decide +kernel,show 43009^3=41^3*1049^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv41 cv1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43009 8919469 55380191088079=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43009 8919469 43728625514412=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43009 8919469 62273683636884=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43009 8919469 36835132965607=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 43009 8919469 35828307935317=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 43009 8919469 24176742361650=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 43009 8919469 42721800484122=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 43009 8919469 17283249812845=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 43009 8919469 7555532279360=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 43009 8919469 75460900155422=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 43009 8919469 14449024828165=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 43009 8919469 68567407606617=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 43009 8919469 4096033294307=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 43009 8919469 72001401170369=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 43009 8919469 10989525843112=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 43009 8919469 65107908621564=false := by decide +kernel
theorem low43009 : SquareGoal 43009:=by
  apply via_roots (ps:=mods) (T:=8919469) (by decide) (by decide) (by decide) cover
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
