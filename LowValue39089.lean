import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[43348902942254,16377131519715,29345553120907,30380481341062]
private def r39089 : RootData:=⟨39089,43348902942254⟩
private theorem cv39089 : Covers (39089^3) r39089.rs := r39089.cover (by unfold RootData.ok r39089; norm_num)
private theorem cover : Covers (39089^3) roots:=by
  rw [show roots=r39089.rs by decide +kernel]
  exact cv39089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39089 7728262 43348902942254=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39089 7728262 16377131519715=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39089 7728262 29345553120907=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39089 7728262 30380481341062=false := by decide +kernel
theorem low39089 : SquareGoal 39089:=by
  apply via_roots (ps:=mods) (T:=7728262) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
