import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[56166151447711,9551680067474,16745675311602,48972156203583,64541612058527,17927140678290,25121135922418,57347616814399,41813124728848,69291945474612,2392648592739,34619129484720,4801346651389,32280167397153,39474162641281,71700643533262]
private def r97 : RootData:=⟨97,391944⟩
private theorem cv97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r433 : RootData:=⟨433,37219735⟩
private theorem cv433 : Covers (433^3) r433.rs := r433.cover (by unfold RootData.ok r433; norm_num)
private theorem cover : Covers (42001^3) roots:=by
  rw [show roots=compose (97^3) (433^3) r97.rs r433.rs by decide +kernel,show 42001^3=97^3*433^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv97 cv433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42001 8607746 56166151447711=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42001 8607746 9551680067474=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42001 8607746 16745675311602=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42001 8607746 48972156203583=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 42001 8607746 64541612058527=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 42001 8607746 17927140678290=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 42001 8607746 25121135922418=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 42001 8607746 57347616814399=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 42001 8607746 41813124728848=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 42001 8607746 69291945474612=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 42001 8607746 2392648592739=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 42001 8607746 34619129484720=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 42001 8607746 4801346651389=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 42001 8607746 32280167397153=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 42001 8607746 39474162641281=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 42001 8607746 71700643533262=false := by decide +kernel
theorem low42001 : SquareGoal 42001:=by
  apply via_roots (ps:=mods) (T:=8607746) (by decide) (by decide) (by decide) cover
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
