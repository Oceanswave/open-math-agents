import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[18864464955193,112487696404344,86488577356302,44863584003235]
private def r50833 : RootData:=⟨50833,18864464955193⟩
private theorem cv50833 : Covers (50833^3) r50833.rs := r50833.cover (by unfold RootData.ok r50833; norm_num)
private theorem cover : Covers (50833^3) roots:=by
  rw [show roots=r50833.rs by decide +kernel]
  exact cv50833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50833 11460897 18864464955193=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50833 11460897 112487696404344=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50833 11460897 86488577356302=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50833 11460897 44863584003235=false := by decide +kernel
theorem low50833 : SquareGoal 50833:=by
  apply via_roots (ps:=mods) (T:=11460897) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
