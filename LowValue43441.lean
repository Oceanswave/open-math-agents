import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[34717461705520,47260939109601,33876997116217,48101403698904]
private def r43441 : RootData:=⟨43441,34717461705520⟩
private theorem cv43441 : Covers (43441^3) r43441.rs := r43441.cover (by unfold RootData.ok r43441; norm_num)
private theorem cover : Covers (43441^3) roots:=by
  rw [show roots=r43441.rs by decide +kernel]
  exact cv43441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43441 9054192 34717461705520=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43441 9054192 47260939109601=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43441 9054192 33876997116217=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43441 9054192 48101403698904=false := by decide +kernel
theorem low43441 : SquareGoal 43441:=by
  apply via_roots (ps:=mods) (T:=9054192) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
