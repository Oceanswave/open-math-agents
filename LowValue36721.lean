import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[37092853191842,12422912441519,47878654960241,1637110673120]
private def r36721 : RootData:=⟨36721,37092853191842⟩
private theorem cv36721 : Covers (36721^3) r36721.rs := r36721.cover (by unfold RootData.ok r36721; norm_num)
private theorem cover : Covers (36721^3) roots:=by
  rw [show roots=r36721.rs by decide +kernel]
  exact cv36721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36721 7036743 37092853191842=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36721 7036743 12422912441519=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36721 7036743 47878654960241=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36721 7036743 1637110673120=false := by decide +kernel
theorem low36721 : SquareGoal 36721:=by
  apply via_roots (ps:=mods) (T:=7036743) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
