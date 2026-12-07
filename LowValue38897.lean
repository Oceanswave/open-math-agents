import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[15517180946682,21977154367195,50146125658137,46198460816013,36873096793078,43333070213591,12651790344260,8704125502136,47446595170656,53906568591169,23225288721838,19277623879714,4943682569104,11403655989617,39572627280559,35624962438435]
private def r97 : RootData:=⟨97,391944⟩
private theorem cv97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r401 : RootData:=⟨401,37850836⟩
private theorem cv401 : Covers (401^3) r401.rs := r401.cover (by unfold RootData.ok r401; norm_num)
private theorem cover : Covers (38897^3) roots:=by
  rw [show roots=compose (97^3) (401^3) r97.rs r401.rs by decide +kernel,show 38897^3=97^3*401^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv97 cv401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38897 7671391 15517180946682=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38897 7671391 21977154367195=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38897 7671391 50146125658137=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38897 7671391 46198460816013=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 38897 7671391 36873096793078=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 38897 7671391 43333070213591=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 38897 7671391 12651790344260=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 38897 7671391 8704125502136=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 38897 7671391 47446595170656=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 38897 7671391 53906568591169=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 38897 7671391 23225288721838=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 38897 7671391 19277623879714=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 38897 7671391 4943682569104=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 38897 7671391 11403655989617=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 38897 7671391 39572627280559=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 38897 7671391 35624962438435=false := by decide +kernel
theorem low38897 : SquareGoal 38897:=by
  apply via_roots (ps:=mods) (T:=7671391) (by decide) (by decide) (by decide) cover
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
