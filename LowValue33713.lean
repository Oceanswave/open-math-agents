import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10470767050112,27846294947985,1592700220322,36724361777775]
private def r33713 : RootData:=⟨33713,10470767050112⟩
private theorem cv33713 : Covers (33713^3) r33713.rs := r33713.cover (by unfold RootData.ok r33713; norm_num)
private theorem cover : Covers (33713^3) roots:=by
  rw [show roots=r33713.rs by decide +kernel]
  exact cv33713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33713 6190077 10470767050112=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33713 6190077 27846294947985=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33713 6190077 1592700220322=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33713 6190077 36724361777775=false := by decide +kernel
theorem low33713 : SquareGoal 33713:=by
  apply via_roots (ps:=mods) (T:=6190077) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
