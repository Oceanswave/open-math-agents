import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[16715085224409,12734153063432,23604390091284,5844848196557]
private def r30881 : RootData:=⟨30881,16715085224409⟩
private theorem cv30881 : Covers (30881^3) r30881.rs := r30881.cover (by unfold RootData.ok r30881; norm_num)
private theorem cover : Covers (30881^3) roots:=by
  rw [show roots=r30881.rs by decide +kernel]
  exact cv30881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30881 5426715 16715085224409=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30881 5426715 12734153063432=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30881 5426715 23604390091284=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30881 5426715 5844848196557=false := by decide +kernel
theorem low30881 : SquareGoal 30881:=by
  apply via_roots (ps:=mods) (T:=5426715) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
