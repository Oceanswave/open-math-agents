import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[9369282368424,33262587831137,12653025974717,29978844224844,6883138428384,30776443891097,10166882034677,27492700284804,39906933241835,23654512445027,3044950588607,20370768838734,16491213814494,238793017686,19774957420787,37100775670914]
private def r97 : RootData:=⟨97,391944⟩
private theorem cv97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r353 : RootData:=⟨353,12280447⟩
private theorem cv353 : Covers (353^3) r353.rs := r353.cover (by unfold RootData.ok r353; norm_num)
private theorem cover : Covers (34241^3) roots:=by
  rw [show roots=compose (97^3) (353^3) r97.rs r353.rs by decide +kernel,show 34241^3=97^3*353^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv97 cv353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34241 6336065 9369282368424=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34241 6336065 33262587831137=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34241 6336065 12653025974717=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34241 6336065 29978844224844=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 34241 6336065 6883138428384=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 34241 6336065 30776443891097=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 34241 6336065 10166882034677=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 34241 6336065 27492700284804=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 34241 6336065 39906933241835=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 34241 6336065 23654512445027=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 34241 6336065 3044950588607=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 34241 6336065 20370768838734=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 34241 6336065 16491213814494=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 34241 6336065 238793017686=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 34241 6336065 19774957420787=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 34241 6336065 37100775670914=false := by decide +kernel
theorem low34241 : SquareGoal 34241:=by
  apply via_roots (ps:=mods) (T:=6336065) (by decide) (by decide) (by decide) cover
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
