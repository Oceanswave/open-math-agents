import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[54635432382883,45222210550109,20641839766300,79215803166692,55406765777588,45993543944814,21413173161005,79987136561397,66830758556612,57417536723838,32837165940029,91411129340421,43211439603859,33798217771085,9217846987276,67791810387668]
private def r193 : RootData:=⟨193,1048998⟩
private theorem cv193 : Covers (193^3) r193.rs := r193.cover (by unfold RootData.ok r193; norm_num)
private def r241 : RootData:=⟨241,470221⟩
private theorem cv241 : Covers (241^3) r241.rs := r241.cover (by unfold RootData.ok r241; norm_num)
private theorem cover : Covers (46513^3) roots:=by
  rw [show roots=compose (193^3) (241^3) r193.rs r241.rs by decide +kernel,show 46513^3=193^3*241^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv193 cv241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46513 10031399 54635432382883=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46513 10031399 45222210550109=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46513 10031399 20641839766300=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46513 10031399 79215803166692=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 46513 10031399 55406765777588=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 46513 10031399 45993543944814=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 46513 10031399 21413173161005=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 46513 10031399 79987136561397=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 46513 10031399 66830758556612=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 46513 10031399 57417536723838=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 46513 10031399 32837165940029=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 46513 10031399 91411129340421=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 46513 10031399 43211439603859=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 46513 10031399 33798217771085=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 46513 10031399 9217846987276=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 46513 10031399 67791810387668=false := by decide +kernel
theorem low46513 : SquareGoal 46513:=by
  apply via_roots (ps:=mods) (T:=10031399) (by decide) (by decide) (by decide) cover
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
