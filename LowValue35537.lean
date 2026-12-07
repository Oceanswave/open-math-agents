import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12718554730751,32160353868402,212320743897,44666587855256]
private def r35537 : RootData:=⟨35537,12718554730751⟩
private theorem cv35537 : Covers (35537^3) r35537.rs := r35537.cover (by unfold RootData.ok r35537; norm_num)
private theorem cover : Covers (35537^3) roots:=by
  rw [show roots=r35537.rs by decide +kernel]
  exact cv35537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35537 6699172 12718554730751=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35537 6699172 32160353868402=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35537 6699172 212320743897=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35537 6699172 44666587855256=false := by decide +kernel
theorem low35537 : SquareGoal 35537:=by
  apply via_roots (ps:=mods) (T:=6699172) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
