import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24932179547167,14820891981522,35746428351462,4006643177227]
private def r34129 : RootData:=⟨34129,24932179547167⟩
private theorem cv34129 : Covers (34129^3) r34129.rs := r34129.cover (by unfold RootData.ok r34129; norm_num)
private theorem cover : Covers (34129^3) roots:=by
  rw [show roots=r34129.rs by decide +kernel]
  exact cv34129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34129 6305003 24932179547167=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34129 6305003 14820891981522=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34129 6305003 35746428351462=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34129 6305003 4006643177227=false := by decide +kernel
theorem low34129 : SquareGoal 34129:=by
  apply via_roots (ps:=mods) (T:=6305003) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
