import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[67429456242095,47762477505231,56501769602674,58690164144652,34851631968146,15184653231282,23923945328725,26112339870703,77156792793333,57489814056469,66229106153912,68417500695890,25124295416908,5457316680044,14196608777487,16385003319465]
private def r97 : RootData:=⟨97,391944⟩
private theorem cv97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r449 : RootData:=⟨449,64726166⟩
private theorem cv449 : Covers (449^3) r449.rs := r449.cover (by unfold RootData.ok r449; norm_num)
private theorem cover : Covers (43553^3) roots:=by
  rw [show roots=compose (97^3) (449^3) r97.rs r449.rs by decide +kernel,show 43553^3=97^3*449^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv97 cv449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43553 9089230 67429456242095=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43553 9089230 47762477505231=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43553 9089230 56501769602674=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43553 9089230 58690164144652=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 43553 9089230 34851631968146=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 43553 9089230 15184653231282=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 43553 9089230 23923945328725=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 43553 9089230 26112339870703=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 43553 9089230 77156792793333=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 43553 9089230 57489814056469=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 43553 9089230 66229106153912=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 43553 9089230 68417500695890=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 43553 9089230 25124295416908=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 43553 9089230 5457316680044=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 43553 9089230 14196608777487=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 43553 9089230 16385003319465=false := by decide +kernel
theorem low43553 : SquareGoal 43553:=by
  apply via_roots (ps:=mods) (T:=9089230) (by decide) (by decide) (by decide) cover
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
