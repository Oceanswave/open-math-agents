import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[30063053824535,22416430270806,10329403412348,7219572384224,12514078027963,4867454474234,27710935914545,24601104886421,33883325210736,26236701657007,14149674798549,11039843770425,8693806641762,1047183088033,23890664528344,20780833500220]
private def r97 : RootData:=⟨97,391944⟩
private theorem cv97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r337 : RootData:=⟨337,35979553⟩
private theorem cv337 : Covers (337^3) r337.rs := r337.cover (by unfold RootData.ok r337; norm_num)
private theorem cover : Covers (32689^3) roots:=by
  rw [show roots=compose (97^3) (337^3) r97.rs r337.rs by decide +kernel,show 32689^3=97^3*337^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv97 cv337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32689 5910203 30063053824535=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32689 5910203 22416430270806=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32689 5910203 10329403412348=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32689 5910203 7219572384224=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 32689 5910203 12514078027963=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 32689 5910203 4867454474234=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 32689 5910203 27710935914545=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 32689 5910203 24601104886421=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 32689 5910203 33883325210736=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 32689 5910203 26236701657007=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 32689 5910203 14149674798549=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 32689 5910203 11039843770425=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 32689 5910203 8693806641762=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 32689 5910203 1047183088033=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 32689 5910203 23890664528344=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 32689 5910203 20780833500220=false := by decide +kernel
theorem low32689 : SquareGoal 32689:=by
  apply via_roots (ps:=mods) (T:=5910203) (by decide) (by decide) (by decide) cover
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
