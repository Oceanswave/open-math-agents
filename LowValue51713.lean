import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[7007768069032,131284913855065,97444424429281,40848257494816]
private def r51713 : RootData:=⟨51713,7007768069032⟩
private theorem cv51713 : Covers (51713^3) r51713.rs := r51713.cover (by unfold RootData.ok r51713; norm_num)
private theorem cover : Covers (51713^3) roots:=by
  rw [show roots=r51713.rs by decide +kernel]
  exact cv51713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51713 11759790 7007768069032=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51713 11759790 131284913855065=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51713 11759790 97444424429281=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51713 11759790 40848257494816=false := by decide +kernel
theorem low51713 : SquareGoal 51713:=by
  apply via_roots (ps:=mods) (T:=11759790) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
