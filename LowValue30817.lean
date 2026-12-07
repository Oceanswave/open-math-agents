import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[28090512012566,1176007335947,7114383327269,22152136021244]
private def r30817 : RootData:=⟨30817,28090512012566⟩
private theorem cv30817 : Covers (30817^3) r30817.rs := r30817.cover (by unfold RootData.ok r30817; norm_num)
private theorem cover : Covers (30817^3) roots:=by
  rw [show roots=r30817.rs by decide +kernel]
  exact cv30817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30817 5409853 28090512012566=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30817 5409853 1176007335947=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30817 5409853 7114383327269=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30817 5409853 22152136021244=false := by decide +kernel
theorem low30817 : SquareGoal 30817:=by
  apply via_roots (ps:=mods) (T:=5409853) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
