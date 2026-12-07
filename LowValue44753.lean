import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[88046602195144,1586093950633,1950937421264,87681758724513]
private def r44753 : RootData:=⟨44753,88046602195144⟩
private theorem cv44753 : Covers (44753^3) r44753.rs := r44753.cover (by unfold RootData.ok r44753; norm_num)
private theorem cover : Covers (44753^3) roots:=by
  rw [show roots=r44753.rs by decide +kernel]
  exact cv44753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44753 9467454 88046602195144=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44753 9467454 1586093950633=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44753 9467454 1950937421264=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44753 9467454 87681758724513=false := by decide +kernel
theorem low44753 : SquareGoal 44753:=by
  apply via_roots (ps:=mods) (T:=9467454) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
