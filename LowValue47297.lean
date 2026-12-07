import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[25227633005639,80576049661434,77449207113694,28354475553379]
private def r47297 : RootData:=⟨47297,25227633005639⟩
private theorem cv47297 : Covers (47297^3) r47297.rs := r47297.cover (by unfold RootData.ok r47297; norm_num)
private theorem cover : Covers (47297^3) roots:=by
  rw [show roots=r47297.rs by decide +kernel]
  exact cv47297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47297 10286091 25227633005639=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47297 10286091 80576049661434=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47297 10286091 77449207113694=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47297 10286091 28354475553379=false := by decide +kernel
theorem low47297 : SquareGoal 47297:=by
  apply via_roots (ps:=mods) (T:=10286091) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
