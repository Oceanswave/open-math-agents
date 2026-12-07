import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22314069693859,6050183879614,10427021765370,17937231808103]
private def r30497 : RootData:=⟨30497,22314069693859⟩
private theorem cv30497 : Covers (30497^3) r30497.rs := r30497.cover (by unfold RootData.ok r30497; norm_num)
private theorem cover : Covers (30497^3) roots:=by
  rw [show roots=r30497.rs by decide +kernel]
  exact cv30497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30497 5325810 22314069693859=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30497 5325810 6050183879614=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30497 5325810 10427021765370=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30497 5325810 17937231808103=false := by decide +kernel
theorem low30497 : SquareGoal 30497:=by
  apply via_roots (ps:=mods) (T:=5325810) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
